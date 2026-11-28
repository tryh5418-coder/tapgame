import hashlib
import hmac
import json
import os
import time
import urllib.request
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

MAX_ENERGY = 500
REGEN_PER_SEC = 1.0
REF_BONUS = 1000
MAX_POWER = 10
MAX_TAPS_PER_REQUEST = 100

DAILY_BASE = 100       # day 1 = 100, day 2 = 200 ... capped at day 7
DAILY_MAX_DAYS = 7
CHANNEL_REWARD = 2000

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
        cur = conn.execute(
            """INSERT INTO users(id,name,points,energy,updated,referrer)
               VALUES(%s,%s,%s,%s,%s,%s) ON CONFLICT (id) DO NOTHING""",
            (user["id"], user.get("first_name", "Player"), REF_BONUS if ref else 0, MAX_ENERGY, now, ref),
        )
        if cur.rowcount == 1 and ref:
            conn.execute("UPDATE users SET points=points+%s WHERE id=%s", (REF_BONUS, ref))
        row = conn.execute(
            "SELECT * FROM users WHERE id=%s FOR UPDATE", (user["id"],)
        ).fetchone()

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


def public(row, energy):
    return {
        "points": int(row["points"]),
        "energy": int(energy),
        "max": MAX_ENERGY,
        "power": row["tap_power"],
        "cost": upgrade_cost(row["tap_power"]) if row["tap_power"] < MAX_POWER else None,
        "id": row["id"],
        "daily": daily_info(row),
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


@app.get("/api/me")
def me(x_init_data: str = Header(...)):
    user, start_param = verify_init_data(x_init_data)
    with db() as conn:
        row, energy, now = get_state(conn, user, start_param)
        conn.execute("UPDATE users SET energy=%s, updated=%s WHERE id=%s", (energy, now, row["id"]))
        return public(row, energy)


class Tap(BaseModel):
    count: int


@app.post("/api/tap")
def tap(body: Tap, x_init_data: str = Header(...)):
    user, _ = verify_init_data(x_init_data)
    count = max(0, min(body.count, MAX_TAPS_PER_REQUEST))
    with db() as conn:
        row, energy, now = get_state(conn, user)
        n = min(count, int(energy))  # each tap costs 1 energy
        energy -= n
        conn.execute(
            "UPDATE users SET points=points+%s, energy=%s, updated=%s WHERE id=%s",
            (n * row["tap_power"], energy, now, row["id"]),
        )
        row = conn.execute("SELECT * FROM users WHERE id=%s", (row["id"],)).fetchone()
        return public(row, energy)


@app.post("/api/upgrade")
def upgrade(x_init_data: str = Header(...)):
    user, _ = verify_init_data(x_init_data)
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
        return public(row, energy)


@app.post("/api/daily")
def daily(x_init_data: str = Header(...)):
    user, _ = verify_init_data(x_init_data)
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
        return public(row, energy)


@app.post("/api/task/channel")
def task_channel(x_init_data: str = Header(...)):
    user, _ = verify_init_data(x_init_data)
    if not CHANNEL:
        raise HTTPException(404, "No channel quest")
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
        return public(row, energy)


@app.get("/api/leaderboard")
def leaderboard(x_init_data: str = Header(...)):
    verify_init_data(x_init_data)
    with db() as conn:
        rows = conn.execute("SELECT name, points FROM users ORDER BY points DESC LIMIT 10").fetchall()
        return [{"name": r["name"], "points": int(r["points"])} for r in rows]


@app.get("/")
def index():
    return FileResponse("static/index.html")
