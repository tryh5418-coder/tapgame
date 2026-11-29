import hashlib
import hmac
import json
import os
import threading
import time
import urllib.request
from collections import defaultdict, deque
from urllib.parse import parse_qsl, quote

import psycopg
from fastapi import FastAPI, Header, HTTPException
from fastapi.responses import FileResponse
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


@app.get("/")
def index():
    # no-cache = always check for a newer page (fast 304 reply if unchanged)
    return FileResponse("static/index.html", headers={"Cache-Control": "no-cache"})
