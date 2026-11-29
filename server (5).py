import base64
import hashlib
import hmac
import json
import os
import re
import threading
import time
import urllib.request
from collections import defaultdict, deque
from urllib.parse import parse_qsl, quote

import psycopg
from fastapi import FastAPI, Header, HTTPException
from fastapi.responses import FileResponse, JSONResponse, Response
from psycopg.rows import dict_row
from pydantic import BaseModel

BOT_TOKEN = os.environ["BOT_TOKEN"]
DATABASE_URL = os.environ["DATABASE_URL"]

# Optional: set CHANNEL_USERNAME (e.g. @elinorsworld) in Render to turn on the channel quest.
# The bot must be an admin of that channel so it can check who joined.
CHANNEL = os.environ.get("CHANNEL_USERNAME", "").strip()
if CHANNEL and not CHANNEL.startswith("@"):
    CHANNEL = "@" + CHANNEL

# Optional: set BANNED_IDS in Render (e.g. 111111,222222) to block cheaters by Telegram ID.
BANNED = set()
for _part in os.environ.get("BANNED_IDS", "").replace(" ", "").split(","):
    if _part.isdigit():
        BANNED.add(int(_part))

# Public web address of the game, used by the TON Connect manifest.
# On Render this is found automatically; set PUBLIC_URL only if you use your own domain.
PUBLIC_URL = (
    os.environ.get("PUBLIC_URL")
    or os.environ.get("RENDER_EXTERNAL_URL")
    or "https://tapgame-f26j.onrender.com"
).rstrip("/")

# A TON address in raw form, like 0:abcdef... (64 hex characters)
WALLET_RE = re.compile(r"^-?[0-9]{1,3}:[0-9a-fA-F]{64}$")

MAX_ENERGY = 500
REGEN_PER_SEC = 1.0
REF_BONUS = 1000
MAX_POWER = 10
MAX_TAPS_PER_REQUEST = 100

DAILY_BASE = 100       # day 1 = 100, day 2 = 200 ... capped at day 7
DAILY_MAX_DAYS = 7
CHANNEL_REWARD = 2000

# ---- Anti-abuse settings ----
QUALIFY_TAPS = 200         # an invited friend must tap this many times before any bonus is paid
DAILY_REF_CAP = 30         # most invited friends that can qualify for one inviter per day
REQUESTS_PER_WINDOW = 12   # max API calls per player in the window below
REQUEST_WINDOW = 2.0       # seconds
TAP_RATE = 30.0            # taps per second allowed on average
TAP_BURST = 100.0          # taps allowed in one quick burst after a pause
CHANNEL_COOLDOWN = 10.0    # seconds between channel checks (each one calls Telegram)

# One-time quests: progress = how many friends joined through your link
ONE_TIME = {
    "invite3": {"title": "Invite 3 active friends", "need": 3, "reward": 3000},
    "invite10": {"title": "Invite 10 active friends", "need": 10, "reward": 10000},
}
# Daily quests: progress = taps made today (resets at 00:00 UTC)
DAILY = {
    "tap100": {"title": "Tap 100 times", "need": 100, "reward": 300},
    "tap500": {"title": "Tap 500 times", "need": 500, "reward": 1500},
}

app = FastAPI()


def db():
    # prepare_threshold=None keeps this working with Supabase's connection pooler
    return psycopg.connect(DATABASE_URL, row_factory=dict_row, prepare_threshold=None)


with db() as c:
    c.execute(
        """CREATE TABLE IF NOT EXISTS users(
            id BIGINT PRIMARY KEY,
            name TEXT,
            points BIGINT DEFAULT 0,
            energy DOUBLE PRECISION DEFAULT 500,
            updated DOUBLE PRECISION,
            tap_power INTEGER DEFAULT 1,
            referrer BIGINT
        )"""
    )
    # New columns for daily rewards and quests (safe to run every start)
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS last_claim BIGINT DEFAULT 0")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS streak INTEGER DEFAULT 0")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS task_channel BOOLEAN DEFAULT FALSE")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS quests_done TEXT DEFAULT ''")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS taps_today INTEGER DEFAULT 0")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS q_day BIGINT DEFAULT 0")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS daily_done TEXT DEFAULT ''")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS taps_total BIGINT DEFAULT 0")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS ref_paid_day BIGINT DEFAULT 0")
    # ref_paid: has this invited friend qualified yet? Older friends were already paid under the
    # old rules, so mark them paid ONCE, the first time this column is created.
    _had_ref_paid = c.execute(
        "SELECT 1 FROM information_schema.columns "
        "WHERE table_schema = current_schema() AND table_name = 'users' AND column_name = 'ref_paid'"
    ).fetchone()
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS ref_paid BOOLEAN DEFAULT FALSE")
    if not _had_ref_paid:
        c.execute("UPDATE users SET ref_paid = TRUE WHERE referrer IS NOT NULL")
    c.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS wallet TEXT")
    c.execute("CREATE INDEX IF NOT EXISTS users_referrer_idx ON users(referrer)")


def verify_init_data(init_data: str):
    """Check Telegram's signature so nobody can fake a user or their points."""
    data = dict(parse_qsl(init_data, keep_blank_values=True))
    received = data.pop("hash", None)
    if not received:
        raise HTTPException(401, "Missing hash")
    check = "\n".join(f"{k}={v}" for k, v in sorted(data.items()))
    secret = hmac.new(b"WebAppData", BOT_TOKEN.encode(), hashlib.sha256).digest()
    calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(calc, received):
        raise HTTPException(401, "Bad signature")
    if time.time() - int(data.get("auth_date", 0)) > 86400:
        raise HTTPException(401, "Session expired")
    return json.loads(data["user"]), data.get("start_param")


_lock = threading.Lock()
_hits = defaultdict(deque)   # player id -> times of recent API calls
_tap_bucket = {}             # player id -> (taps available, last time)
_channel_last = {}           # player id -> last channel check


def check_rate(user_id: int):
    """Allow only a human-sized number of API calls per player."""
    now = time.monotonic()
    with _lock:
        if len(_hits) > 5000:  # tidy up memory
            for uid in [u for u, q in _hits.items() if not q or now - q[-1] > REQUEST_WINDOW]:
                del _hits[uid]
        q = _hits[user_id]
        while q and now - q[0] > REQUEST_WINDOW:
            q.popleft()
        if len(q) >= REQUESTS_PER_WINDOW:
            raise HTTPException(429, "Too many requests, slow down")
        q.append(now)


def take_taps(user_id: int, wanted: int) -> int:
    """Speed limit for taps: returns how many of the wanted taps are allowed right now."""
    now = time.monotonic()
    with _lock:
        if len(_tap_bucket) > 5000:
            for uid in [u for u, (_, t) in _tap_bucket.items() if now - t > 60]:
                del _tap_bucket[uid]
        tokens, last = _tap_bucket.get(user_id, (TAP_BURST, now))
        tokens = min(TAP_BURST, tokens + (now - last) * TAP_RATE)
        n = int(min(wanted, tokens))
        _tap_bucket[user_id] = (tokens - n, now)
        return n


def auth(init_data: str):
    """Verify the player, block banned accounts, and rate-limit."""
    user, start_param = verify_init_data(init_data)
    if user["id"] in BANNED:
        raise HTTPException(403, "Account blocked")
    check_rate(user["id"])
    return user, start_param


def upgrade_cost(power: int) -> int:
    return 100 * 2 ** (power - 1)


def get_state(conn, user, start_param=None):
    now = time.time()
    row = conn.execute(
        "SELECT * FROM users WHERE id=%s FOR UPDATE", (user["id"],)
    ).fetchone()

    if row is None:
        ref = None
        if start_param and start_param.startswith("ref_"):
            try:
                candidate = int(start_param[4:])
            except ValueError:
                candidate = None
            if (
                candidate
                and candidate != user["id"]
                and conn.execute("SELECT 1 FROM users WHERE id=%s", (candidate,)).fetchone()
            ):
                ref = candidate
        # The invite bonus is paid later, once this player has really played (see maybe_qualify_referral)
        conn.execute(
            """INSERT INTO users(id,name,points,energy,updated,referrer)
               VALUES(%s,%s,%s,%s,%s,%s) ON CONFLICT (id) DO NOTHING""",
            (user["id"], str(user.get("first_name", "Player"))[:40], 0, MAX_ENERGY, now, ref),
        )
        row = conn.execute(
            "SELECT * FROM users WHERE id=%s FOR UPDATE", (user["id"],)
        ).fetchone()

    # New UTC day: reset today's tap count and daily quest claims
    today = int(now // 86400)
    if (row["q_day"] or 0) != today:
        conn.execute(
            "UPDATE users SET q_day=%s, taps_today=0, daily_done='' WHERE id=%s",
            (today, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()

    energy = min(MAX_ENERGY, row["energy"] + (now - row["updated"]) * REGEN_PER_SEC)
    return row, energy, now


def daily_info(row):
    # A "day" is a UTC day, so the reward resets at 00:00 UTC for everyone.
    today = int(time.time() // 86400)
    last = row["last_claim"] or 0
    streak = row["streak"] or 0
    if last == today:
        return {"can_claim": False, "streak": streak, "reward": 0}
    next_streak = streak + 1 if last == today - 1 else 1
    shown = streak if last == today - 1 else 0
    return {
        "can_claim": True,
        "streak": shown,
        "reward": DAILY_BASE * min(next_streak, DAILY_MAX_DAYS),
    }


def id_set(text):
    return set(x for x in (text or "").split(",") if x)


def invited_count(conn, user_id):
    return conn.execute(
        "SELECT COUNT(*) AS n FROM users WHERE referrer=%s AND ref_paid", (user_id,)
    ).fetchone()["n"]


def quests_payload(conn, row):
    invited = invited_count(conn, row["id"])
    done = id_set(row["quests_done"])
    daily_done = id_set(row["daily_done"])
    taps = row["taps_today"] or 0
    out = []
    for qid, q in ONE_TIME.items():
        out.append({
            "id": qid, "title": q["title"], "need": q["need"], "reward": q["reward"],
            "progress": min(invited, q["need"]), "claimed": qid in done, "daily": False,
        })
    for qid, q in DAILY.items():
        out.append({
            "id": qid, "title": q["title"], "need": q["need"], "reward": q["reward"],
            "progress": min(taps, q["need"]), "claimed": qid in daily_done, "daily": True,
        })
    return out


def public(conn, row, energy):
    return {
        "points": int(row["points"]),
        "energy": int(energy),
        "max": MAX_ENERGY,
        "power": row["tap_power"],
        "cost": upgrade_cost(row["tap_power"]) if row["tap_power"] < MAX_POWER else None,
        "id": row["id"],
        "daily": daily_info(row),
        "quests": quests_payload(conn, row),
        "wallet": row["wallet"],
        "channel": {
            "available": bool(CHANNEL),
            "done": bool(row["task_channel"]),
            "link": ("https://t.me/" + CHANNEL[1:]) if CHANNEL else "",
            "reward": CHANNEL_REWARD,
        },
    }


def is_channel_member(user_id: int) -> bool:
    url = (
        f"https://api.telegram.org/bot{BOT_TOKEN}/getChatMember"
        f"?chat_id={quote(CHANNEL)}&user_id={user_id}"
    )
    try:
        with urllib.request.urlopen(url, timeout=8) as r:
            data = json.load(r)
        return bool(data.get("ok")) and data["result"]["status"] in (
            "member",
            "administrator",
            "creator",
        )
    except Exception:
        return False


def maybe_qualify_referral(conn, row, n, now):
    """Pay the invite bonus to both players only after the friend has tapped enough."""
    referrer = row["referrer"]
    if not referrer or row["ref_paid"] or n <= 0 or referrer in BANNED:
        return
    if (row["taps_total"] or 0) + n < QUALIFY_TAPS:
        return
    today = int(now // 86400)
    paid_today = conn.execute(
        "SELECT COUNT(*) AS n FROM users WHERE referrer=%s AND ref_paid_day=%s",
        (referrer, today),
    ).fetchone()["n"]
    if paid_today >= DAILY_REF_CAP:
        return  # daily limit reached: this friend qualifies on a later day instead
    conn.execute("UPDATE users SET points=points+%s WHERE id=%s", (REF_BONUS, referrer))
    conn.execute(
        "UPDATE users SET points=points+%s, ref_paid=TRUE, ref_paid_day=%s WHERE id=%s",
        (REF_BONUS, today, row["id"]),
    )


@app.get("/api/me")
def me(x_init_data: str = Header(...)):
    user, start_param = auth(x_init_data)
    with db() as conn:
        row, energy, now = get_state(conn, user, start_param)
        conn.execute("UPDATE users SET energy=%s, updated=%s WHERE id=%s", (energy, now, row["id"]))
        return public(conn, row, energy)


class Tap(BaseModel):
    count: int


@app.post("/api/tap")
def tap(body: Tap, x_init_data: str = Header(...)):
    user, _ = auth(x_init_data)
    count = max(0, min(body.count, MAX_TAPS_PER_REQUEST))
    with db() as conn:
        row, energy, now = get_state(conn, user)
        n = min(count, int(energy))  # each tap costs 1 energy
        n = take_taps(user["id"], n)  # speed limit: scripts can't tap faster than a person
        energy -= n
        conn.execute(
            """UPDATE users SET points=points+%s, taps_today=taps_today+%s,
               taps_total=taps_total+%s, energy=%s, updated=%s WHERE id=%s""",
            (n * row["tap_power"], n, n, energy, now, row["id"]),
        )
        maybe_qualify_referral(conn, row, n, now)
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


@app.post("/api/upgrade")
def upgrade(x_init_data: str = Header(...)):
    user, _ = auth(x_init_data)
    with db() as conn:
        row, energy, now = get_state(conn, user)
        if row["tap_power"] >= MAX_POWER:
            raise HTTPException(400, "Max level")
        cost = upgrade_cost(row["tap_power"])
        if row["points"] < cost:
            raise HTTPException(400, "Not enough points")
        conn.execute(
            "UPDATE users SET points=points-%s, tap_power=tap_power+1, energy=%s, updated=%s WHERE id=%s",
            (cost, energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


@app.post("/api/daily")
def daily(x_init_data: str = Header(...)):
    user, _ = auth(x_init_data)
    with db() as conn:
        row, energy, now = get_state(conn, user)  # row is locked, so no double claims
        today = int(now // 86400)
        last = row["last_claim"] or 0
        if last == today:
            raise HTTPException(400, "Already claimed today")
        streak = (row["streak"] or 0) + 1 if last == today - 1 else 1
        reward = DAILY_BASE * min(streak, DAILY_MAX_DAYS)
        conn.execute(
            """UPDATE users SET points=points+%s, streak=%s, last_claim=%s,
               energy=%s, updated=%s WHERE id=%s""",
            (reward, streak, today, energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


@app.post("/api/task/channel")
def task_channel(x_init_data: str = Header(...)):
    user, _ = auth(x_init_data)
    if not CHANNEL:
        raise HTTPException(404, "No channel quest")
    now_m = time.monotonic()
    with _lock:
        last = _channel_last.get(user["id"])
        if last is not None and now_m - last < CHANNEL_COOLDOWN:
            raise HTTPException(429, "Wait a few seconds")
        _channel_last[user["id"]] = now_m
    # Ask Telegram first, outside the database lock
    if not is_channel_member(user["id"]):
        raise HTTPException(400, "Not a member yet")
    with db() as conn:
        row, energy, now = get_state(conn, user)
        if row["task_channel"]:
            raise HTTPException(400, "Already done")
        conn.execute(
            """UPDATE users SET points=points+%s, task_channel=TRUE,
               energy=%s, updated=%s WHERE id=%s""",
            (CHANNEL_REWARD, energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


@app.post("/api/quest/{qid}")
def claim_quest(qid: str, x_init_data: str = Header(...)):
    user, _ = auth(x_init_data)
    quest = ONE_TIME.get(qid) or DAILY.get(qid)
    if not quest:
        raise HTTPException(404, "Unknown quest")
    is_daily = qid in DAILY
    with db() as conn:
        row, energy, now = get_state(conn, user)  # row is locked, so no double claims
        if is_daily:
            done = id_set(row["daily_done"])
            progress = row["taps_today"] or 0
            column = "daily_done"
        else:
            done = id_set(row["quests_done"])
            progress = invited_count(conn, row["id"])
            column = "quests_done"
        if qid in done:
            raise HTTPException(400, "Already claimed")
        if progress < quest["need"]:
            raise HTTPException(400, "Not finished yet")
        done.add(qid)
        # column comes from the fixed choice above, never from user input
        conn.execute(
            f"UPDATE users SET points=points+%s, {column}=%s, energy=%s, updated=%s WHERE id=%s",
            (quest["reward"], ",".join(sorted(done)), energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


@app.get("/api/leaderboard")
def leaderboard(x_init_data: str = Header(...)):
    auth(x_init_data)
    with db() as conn:
        rows = conn.execute("SELECT id, name, points FROM users ORDER BY points DESC LIMIT 30").fetchall()
        rows = [r for r in rows if r["id"] not in BANNED][:10]
        return [{"name": r["name"], "points": int(r["points"])} for r in rows]


class Wallet(BaseModel):
    address: str


@app.post("/api/wallet")
def save_wallet(body: Wallet, x_init_data: str = Header(...)):
    """Save the player's PUBLIC TON address (optional). No keys or seed phrases are ever involved."""
    user, _ = auth(x_init_data)
    address = body.address.strip()
    if not WALLET_RE.match(address):
        raise HTTPException(400, "That does not look like a TON wallet address")
    with db() as conn:
        row, energy, now = get_state(conn, user)
        conn.execute(
            "UPDATE users SET wallet=%s, energy=%s, updated=%s WHERE id=%s",
            (address.lower(), energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


@app.post("/api/wallet/clear")
def clear_wallet(x_init_data: str = Header(...)):
    user, _ = auth(x_init_data)
    with db() as conn:
        row, energy, now = get_state(conn, user)
        conn.execute(
            "UPDATE users SET wallet=NULL, energy=%s, updated=%s WHERE id=%s",
            (energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(conn, row, energy)


# TON Connect needs this file, publicly readable at the root of your site
@app.get("/tonconnect-manifest.json")
def tonconnect_manifest():
    return JSONResponse(
        {"url": PUBLIC_URL, "name": "Elinor's World", "iconUrl": PUBLIC_URL + "/icon.png"},
        headers={"Access-Control-Allow-Origin": "*", "Cache-Control": "no-cache"},
    )


# The game icon (180x180 PNG) that wallets show when a player connects
ICON_PNG = base64.b64decode(
    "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"
)


@app.get("/icon.png")
def icon():
    return Response(
        content=ICON_PNG,
        media_type="image/png",
        headers={"Access-Control-Allow-Origin": "*", "Cache-Control": "public, max-age=86400"},
    )


@app.get("/")
def index():
    # no-cache = always check for a newer page (fast 304 reply if unchanged)
    return FileResponse("static/index.html", headers={"Cache-Control": "no-cache"})
