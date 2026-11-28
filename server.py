import hashlib
import hmac
import json
import os
import time
from urllib.parse import parse_qsl

import psycopg
from fastapi import FastAPI, Header, HTTPException
from fastapi.responses import FileResponse
from psycopg.rows import dict_row
from pydantic import BaseModel

BOT_TOKEN = os.environ["BOT_TOKEN"]
DATABASE_URL = os.environ["DATABASE_URL"]

MAX_ENERGY = 500
REGEN_PER_SEC = 1.0
REF_BONUS = 1000
MAX_POWER = 10
MAX_TAPS_PER_REQUEST = 100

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


def public(row, energy):
    return {
        "points": int(row["points"]),
        "energy": int(energy),
        "max": MAX_ENERGY,
        "power": row["tap_power"],
        "cost": upgrade_cost(row["tap_power"]) if row["tap_power"] < MAX_POWER else None,
        "id": row["id"],
    }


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


@app.get("/api/leaderboard")
def leaderboard(x_init_data: str = Header(...)):
    verify_init_data(x_init_data)
    with db() as conn:
        rows = conn.execute("SELECT name, points FROM users ORDER BY points DESC LIMIT 10").fetchall()
        return [{"name": r["name"], "points": int(r["points"])} for r in rows]


@app.get("/")
def index():
    return FileResponse("static/index.html")
