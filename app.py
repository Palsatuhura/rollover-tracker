import csv
import io
import json
import os
import secrets
import smtplib
import ssl
import threading
import time
import uuid
from datetime import datetime, timedelta
from email.message import EmailMessage

from flask import (Flask, Response, flash, redirect, render_template, request,
                   session, url_for)
from jinja2 import DictLoader
from werkzeug.security import check_password_hash, generate_password_hash

app = Flask(__name__)
BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(BASE, "rollover.json")
CONFIG = os.path.join(BASE, "config.json")
SECRET_FILE = os.path.join(BASE, ".secret_key")


def _secret():
    if not os.path.exists(SECRET_FILE):
        with open(SECRET_FILE, "w") as f:
            f.write(secrets.token_hex(32))
        os.chmod(SECRET_FILE, 0o600)
    with open(SECRET_FILE) as f:
        return f.read().strip()


app.secret_key = _secret()
app.config.update(SESSION_COOKIE_HTTPONLY=True,
                  SESSION_COOKIE_SAMESITE="Lax",
                  PERMANENT_SESSION_LIFETIME=timedelta(days=14))

LEG_MIN, LEG_MAX = 1.30, 1.50


# ---------- helpers ----------
def money(n):
    return "{:,.0f}".format(n or 0)


app.add_template_filter(money, "money")


def now():
    return datetime.now().isoformat(timespec="minutes")


def new_step():
    return {"o1": None, "o2": None, "res": "", "note": "", "withdrawn": False}


# ---------- storage ----------
def load():
    base = {"current": None, "history": [],
            "limits": {"weekly_loss": 10000, "max_runs_month": 4}}
    if not os.path.exists(DATA):
        return base
    with open(DATA) as f:
        d = json.load(f)
    if "steps" in d and "current" not in d:  # old single-run format
        for s in d["steps"]:
            s.setdefault("note", "")
            s.setdefault("withdrawn", False)
        d.update({"id": uuid.uuid4().hex[:6], "practice": False,
                  "started": now(), "ended": None})
        base["current"] = d
        return base
    d.setdefault("current", None)
    d.setdefault("history", [])
    d.setdefault("limits", base["limits"])
    return d


def save(data):
    with open(DATA, "w") as f:
        json.dump(data, f)


# ---------- logic ----------
def compute(run):
    keep = run["keep"] / 100.0
    stake = run["start"]
    bank = confirmed = 0.0
    wins = played = 0
    over = False
    rows = []
    for s in run["steps"]:
        o1, o2 = s.get("o1"), s.get("o2")
        odds = (o1 * o2) if o1 and o2 else 0
        ret = stake * odds
        row = {"stake": stake, "o1": o1, "o2": o2, "odds": odds, "ret": ret,
               "kept": 0, "next": 0, "res": s["res"],
               "note": s.get("note", ""), "withdrawn": s.get("withdrawn", False)}
        if s["res"]:
            played += 1
        if s["res"] == "W":
            row["kept"] = ret * keep
            row["next"] = ret - row["kept"]
            bank += row["kept"]
            wins += 1
            stake = row["next"]
            if row["withdrawn"]:
                confirmed += row["kept"]
        elif s["res"] == "L":
            over = True
        rows.append(row)
    pl = (bank - run["start"]) if over else (bank + stake - run["start"])
    return {"rows": rows, "bank": bank, "confirmed": confirmed,
            "pending": bank - confirmed, "wins": wins, "played": played,
            "over": over, "stake": stake, "pl": pl,
            "hit_target": run["stop_at"] > 0 and wins >= run["stop_at"]}


def usage(data):
    t = datetime.now()
    week_ago = t - timedelta(days=7)
    weekly_loss, runs_month = 0.0, 0
    runs = list(data["history"])
    if data["current"]:
        runs.append(data["current"])
    for r in runs:
        if r.get("practice"):
            continue
        st = datetime.fromisoformat(r["started"])
        if st.year == t.year and st.month == t.month:
            runs_month += 1
        if r.get("ended") and datetime.fromisoformat(r["ended"]) >= week_ago:
            weekly_loss += max(0, -r["summary"]["pl"])
    return weekly_loss, runs_month


def blocked_reason(data):
    lim = data["limits"]
    wl, rm = usage(data)
    if lim["weekly_loss"] > 0 and wl >= lim["weekly_loss"]:
        return ("Weekly loss limit reached ({} of {}). Real runs are locked. "
                "Practice runs are still allowed.").format(
            money(wl), money(lim["weekly_loss"]))
    if lim["max_runs_month"] > 0 and rm >= lim["max_runs_month"]:
        return ("Monthly run limit reached ({} of {}). Real runs are locked. "
                "Practice runs are still allowed.").format(
            rm, lim["max_runs_month"])
    return None


def stats(history, practice):
    runs = [r for r in history if bool(r.get("practice")) == practice]
    played = sum(r["summary"]["played"] for r in runs)
    won = sum(r["summary"]["wins"] for r in runs)
    net = sum(r["summary"]["pl"] for r in runs)
    return {"runs": len(runs), "played": played, "won": won,
            "rate": (won * 100.0 / played) if played else 0, "net": net}


# ---------- config, login, backup ----------
CFG_LOCK = threading.Lock()
FAILS = {}  # ip -> (failed attempts, time of first failure)


def load_cfg():
    if not os.path.exists(CONFIG):
        return {}
    with open(CONFIG) as f:
        return json.load(f)


def save_cfg(cfg):
    with open(CONFIG, "w") as f:
        json.dump(cfg, f)
    os.chmod(CONFIG, 0o600)


def locked_out(ip):
    count, first = FAILS.get(ip, (0, 0))
    if count >= 5 and time.time() - first < 300:
        return True
    if count >= 5:
        FAILS.pop(ip, None)
    return False


def note_fail(ip):
    count, first = FAILS.get(ip, (0, time.time()))
    FAILS[ip] = (count + 1, first)


@app.before_request
def guard():
    if request.endpoint in ("login", "create_account", "static"):
        return None
    if not load_cfg().get("user"):
        return redirect(url_for("create_account"))
    if not session.get("auth"):
        return redirect(url_for("login"))
    return None


def csv_text(data):
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["run_id", "type", "started", "ended", "outcome", "run_net",
                "step", "leg1", "leg2", "combined", "stake", "result",
                "return", "kept", "withdrawn", "note"])
    for r in data["history"]:
        m = compute(r)
        for i, row in enumerate(m["rows"], 1):
            w.writerow([r["id"], "practice" if r.get("practice") else "real",
                        r["started"], r["ended"], r.get("outcome", ""),
                        round(r["summary"]["pl"]), i, row["o1"], row["o2"],
                        round(row["odds"], 2), round(row["stake"]),
                        row["res"], round(row["ret"]), round(row["kept"]),
                        "yes" if row["withdrawn"] else "no", row["note"]])
    return out.getvalue()


def send_backup(reason="manual"):
    gm = load_cfg().get("gmail", {})
    if not gm.get("address") or not gm.get("app_password"):
        return False, "Gmail is not set up yet."
    data = load()
    msg = EmailMessage()
    msg["Subject"] = "Rollover Tracker backup ({}) {}".format(reason, now())
    msg["From"] = gm["address"]
    msg["To"] = gm.get("to") or gm["address"]
    msg.set_content(
        "Backup attached.\n\n"
        "rollover.json is the full data file. To restore, save it as "
        "rollover.json in the app folder (replace the old one) and restart "
        "the app.\n"
        "rollover_history.csv is for reading in a spreadsheet.\n")
    msg.add_attachment(json.dumps(data, indent=2).encode(),
                       maintype="application", subtype="json",
                       filename="rollover.json")
    msg.add_attachment(csv_text(data).encode(), maintype="text",
                       subtype="csv", filename="rollover_history.csv")
    try:
        with smtplib.SMTP("smtp.gmail.com", 587, timeout=25) as srv:
            srv.starttls(context=ssl.create_default_context())
            srv.login(gm["address"], gm["app_password"])
            srv.send_message(msg)
        ok, status = True, "Sent " + now()
    except smtplib.SMTPAuthenticationError:
        ok, status = False, "Gmail rejected the login. Check the address and the App Password."
    except Exception as e:
        ok, status = False, "Could not send ({}). Check your internet connection.".format(type(e).__name__)
    with CFG_LOCK:
        cfg = load_cfg()
        cfg["last_backup"] = status if ok else "Failed " + now() + ": " + status
        save_cfg(cfg)
    return ok, status


def auto_backup(reason):
    gm = load_cfg().get("gmail", {})
    if gm.get("auto") and gm.get("address") and gm.get("app_password"):
        threading.Thread(target=send_backup, args=(reason,), daemon=True).start()


@app.route("/create-account", methods=["GET", "POST"])
def create_account():
    cfg = load_cfg()
    if cfg.get("user"):
        return redirect(url_for("login"))
    if request.method == "POST":
        u = request.form.get("username", "").strip()
        p = request.form.get("password", "")
        code = os.environ.get("SETUP_CODE", "")
        if code and not secrets.compare_digest(request.form.get("code", "").encode(), code.encode()):
            flash("Wrong setup code.")
            return redirect(url_for("create_account"))
        if len(u) < 3 or len(p) < 8 or p != request.form.get("confirm", ""):
            flash("Username needs 3+ characters, password 8+ characters, and both passwords must match.")
            return redirect(url_for("create_account"))
        with CFG_LOCK:
            cfg = load_cfg()
            cfg["user"] = {"name": u, "hash": generate_password_hash(p)}
            save_cfg(cfg)
        session.clear()
        session["auth"] = True
        session.permanent = True
        return redirect(url_for("settings"))
    return render_template("account.html", need_code=bool(os.environ.get("SETUP_CODE")))


@app.route("/login", methods=["GET", "POST"])
def login():
    cfg = load_cfg()
    if not cfg.get("user"):
        return redirect(url_for("create_account"))
    if session.get("auth"):
        return redirect(url_for("index"))
    if request.method == "POST":
        ip = request.remote_addr or "?"
        if locked_out(ip):
            flash("Too many failed attempts. Wait 5 minutes.")
            return redirect(url_for("login"))
        u = request.form.get("username", "").strip()
        p = request.form.get("password", "")
        user_ok = secrets.compare_digest(u.encode(), cfg["user"]["name"].encode())
        if user_ok and check_password_hash(cfg["user"]["hash"], p):
            FAILS.pop(ip, None)
            session.clear()
            session["auth"] = True
            session.permanent = True
            return redirect(url_for("index"))
        note_fail(ip)
        flash("Wrong username or password.")
        return redirect(url_for("login"))
    return render_template("login.html")


@app.route("/logout", methods=["POST"])
def logout():
    session.clear()
    return redirect(url_for("login"))


@app.route("/settings", methods=["GET", "POST"])
def settings():
    if request.method == "POST":
        addr = request.form.get("address", "").strip()
        pw = request.form.get("app_password", "").replace(" ", "").strip()
        to = request.form.get("to", "").strip()
        if addr and "@" not in addr:
            flash("Enter a valid Gmail address.")
            return redirect(url_for("settings"))
        with CFG_LOCK:
            cfg = load_cfg()
            old = cfg.get("gmail", {})
            if not addr:
                cfg.pop("gmail", None)
            else:
                cfg["gmail"] = {"address": addr, "to": to,
                                "auto": request.form.get("auto") == "on",
                                "app_password": pw or old.get("app_password", "")}
            save_cfg(cfg)
        flash("Gmail settings saved.")
        return redirect(url_for("settings"))
    cfg = load_cfg()
    gm = cfg.get("gmail", {})
    return render_template("settings.html", gm=gm,
                           has_pw=bool(gm.get("app_password")),
                           last=cfg.get("last_backup", "Never"))


@app.route("/backup-now", methods=["POST"])
def backup_now():
    ok, status = send_backup("manual")
    flash("Backup sent to your Gmail." if ok else "Backup failed: " + status)
    return redirect(url_for("settings"))


@app.route("/change-password", methods=["POST"])
def change_password():
    cfg = load_cfg()
    old = request.form.get("old", "")
    new = request.form.get("new", "")
    if (not check_password_hash(cfg["user"]["hash"], old) or len(new) < 8
            or new != request.form.get("confirm", "")):
        flash("Password not changed. Check the current password, use 8+ characters, and make both new passwords match.")
    else:
        with CFG_LOCK:
            cfg = load_cfg()
            cfg["user"]["hash"] = generate_password_hash(new)
            save_cfg(cfg)
        flash("Password changed.")
    return redirect(url_for("settings"))


# ---------- routes ----------
@app.route("/")
def index():
    data = load()
    run = data["current"]
    if not run:
        wl, rm = usage(data)
        return render_template("setup.html", lim=data["limits"], wl=wl, rm=rm,
                               blocked=blocked_reason(data))
    return render_template("tracker.html", s=run, m=compute(run))


@app.route("/new", methods=["POST"])
def new():
    data = load()
    if data["current"]:
        return redirect(url_for("index"))
    practice = request.form.get("practice") == "on"
    try:
        start = float(request.form["start"])
        keep = float(request.form["keep"])
        stop_at = int(request.form["stop_at"])
        assert start > 0 and 0 <= keep <= 90 and stop_at >= 0
    except Exception:
        flash("Check your settings: stake above 0, keep-aside between 0 and 90.")
        return redirect(url_for("index"))
    if not practice:
        reason = blocked_reason(data)
        if reason:
            flash(reason)
            return redirect(url_for("index"))
    data["current"] = {"id": uuid.uuid4().hex[:6], "practice": practice,
                       "started": now(), "ended": None, "start": start,
                       "keep": keep, "stop_at": stop_at, "steps": [new_step()]}
    save(data)
    return redirect(url_for("index"))


@app.route("/limits", methods=["POST"])
def limits():
    data = load()
    try:
        wl = float(request.form["weekly_loss"])
        rm = int(request.form["max_runs_month"])
        assert wl >= 0 and rm >= 0
    except Exception:
        flash("Limits must be 0 or more (0 means off).")
        return redirect(url_for("index"))
    data["limits"] = {"weekly_loss": wl, "max_runs_month": rm}
    save(data)
    flash("Limits saved.")
    return redirect(url_for("index"))


@app.route("/result", methods=["POST"])
def result():
    data = load()
    run = data["current"]
    if not run:
        return redirect(url_for("index"))
    m = compute(run)
    if m["over"] or m["hit_target"]:
        return redirect(url_for("index"))
    res = request.form.get("res")
    if res not in ("W", "L"):
        return redirect(url_for("index"))
    try:
        o1 = float(request.form["o1"])
        o2 = float(request.form["o2"])
        assert o1 > 1 and o2 > 1
    except Exception:
        flash("Enter both leg odds, each above 1.00.")
        return redirect(url_for("index"))
    for n, o in ((1, o1), (2, o2)):
        if o < LEG_MIN or o > LEG_MAX:
            flash("Leg {} odds {} are outside the {}-{} rule.".format(
                n, o, LEG_MIN, LEG_MAX))
    if o1 * o2 > 2.30:
        flash("Combined odds above 2.30 make each step much harder to win.")
    cur = run["steps"][-1]
    cur.update({"o1": o1, "o2": o2, "res": res,
                "note": request.form.get("note", "").strip()[:200],
                "withdrawn": False})
    if res == "W":
        run["steps"].append(new_step())
    save(data)
    auto_backup("result")
    return redirect(url_for("index"))


@app.route("/withdraw/<int:i>", methods=["POST"])
def withdraw(i):
    data = load()
    run = data["current"]
    if run and 0 <= i < len(run["steps"]) and run["steps"][i]["res"] == "W":
        run["steps"][i]["withdrawn"] = not run["steps"][i].get("withdrawn", False)
        save(data)
    return redirect(url_for("index"))


@app.route("/undo", methods=["POST"])
def undo():
    data = load()
    run = data["current"]
    if run:
        for i in range(len(run["steps"]) - 1, -1, -1):
            if run["steps"][i]["res"]:
                run["steps"][i]["res"] = ""
                run["steps"][i]["withdrawn"] = False
                run["steps"] = run["steps"][: i + 1]
                break
        save(data)
    return redirect(url_for("index"))


@app.route("/finish", methods=["POST"])
def finish():
    data = load()
    run = data["current"]
    if not run:
        return redirect(url_for("index"))
    run["steps"] = [s for s in run["steps"] if s["res"]]
    m = compute(run)
    if m["over"]:
        outcome = "Lost"
    elif run["stop_at"] > 0 and m["wins"] >= run["stop_at"]:
        outcome = "Target reached"
    else:
        outcome = "Stopped"
    run["ended"] = now()
    run["outcome"] = outcome
    run["summary"] = {"bank": m["bank"], "pl": m["pl"],
                      "wins": m["wins"], "played": m["played"]}
    data["history"].append(run)
    data["current"] = None
    save(data)
    auto_backup("run finished")
    if m["pending"] > 0:
        flash("Reminder: {} of kept money was not marked as withdrawn.".format(
            money(m["pending"])))
    flash("Run saved to history: {}, net {}.".format(outcome, money(m["pl"])))
    return redirect(url_for("history"))


@app.route("/discard", methods=["POST"])
def discard():
    data = load()
    run = data["current"]
    if run and not any(s["res"] for s in run["steps"]):
        data["current"] = None
        save(data)
    else:
        flash("A run with results can't be discarded. Use Finish run instead.")
    return redirect(url_for("index"))


@app.route("/history")
def history():
    data = load()
    items = [(r, compute(r)) for r in reversed(data["history"])]
    return render_template("history.html", items=items,
                           real=stats(data["history"], False),
                           prac=stats(data["history"], True))


@app.route("/export.csv")
def export():
    data = load()
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["run_id", "type", "started", "ended", "outcome", "run_net",
                "step", "leg1", "leg2", "combined", "stake", "result",
                "return", "kept", "withdrawn", "note"])
    for r in data["history"]:
        m = compute(r)
        for i, row in enumerate(m["rows"], 1):
            w.writerow([r["id"], "practice" if r.get("practice") else "real",
                        r["started"], r["ended"], r.get("outcome", ""),
                        round(r["summary"]["pl"]), i, row["o1"], row["o2"],
                        round(row["odds"], 2), round(row["stake"]),
                        row["res"], round(row["ret"]), round(row["kept"]),
                        "yes" if row["withdrawn"] else "no", row["note"]])
    return Response(out.getvalue(), mimetype="text/csv",
                    headers={"Content-Disposition":
                             "attachment; filename=rollover_history.csv"})


@app.route("/guide")
def guide():
    return render_template("guide.html")


@app.route("/rules")
def rules():
    return render_template("rules.html")


# ---------- templates (kept in this file) ----------
TEMPLATES = {
"base.html": """<!DOCTYPE html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rollover Tracker</title>
<style>
:root{--bg:#f6f7f9;--card:#fff;--text:#1a1d23;--muted:#6a7280;--line:#e1e4ea;--accent:#0f766e;--win:#15803d;--loss:#b91c1c;--warn:#b45309}
@media (prefers-color-scheme:dark){:root{--bg:#14161a;--card:#1d2026;--text:#e8eaee;--muted:#9097a3;--line:#2d313a;--accent:#2dd4bf;--win:#4ade80;--loss:#f87171;--warn:#fbbf24}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--text);font:15px/1.5 system-ui,sans-serif}
.wrap{max-width:720px;margin:0 auto;padding:14px}
nav{display:flex;gap:14px;flex-wrap:wrap;padding:12px 14px;border-bottom:1px solid var(--line);background:var(--card)}
nav a{color:var(--accent);text-decoration:none;font-weight:600}
h1{font-size:21px;margin:6px 0 12px}
h2{font-size:17px;margin:18px 0 6px}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px;margin-bottom:12px}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:10px}
label{display:block;font-size:12px;color:var(--muted);margin-bottom:3px}
input{width:100%;padding:9px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--text);font-size:16px}
button{padding:10px 14px;border-radius:8px;border:1px solid var(--line);background:var(--card);color:var(--text);font-size:15px;cursor:pointer}
.won{background:var(--win);color:#fff;border-color:var(--win)}
.lost{background:var(--loss);color:#fff;border-color:var(--loss)}
.primary{background:var(--accent);color:#000;border-color:var(--accent);font-weight:600}
.stat{padding:10px;border-radius:10px;background:var(--bg)}
.stat b{display:block;font-size:19px;margin-top:2px}
.step{border-top:1px solid var(--line);padding:12px 0}
.step:first-of-type{border-top:0}
.info{color:var(--muted);font-size:13px;margin:8px 0}
.info b{color:var(--text)}
.tag{font-weight:700}.w{color:var(--win)}.l{color:var(--loss)}
.msg{padding:10px;border-radius:8px;margin:10px 0;font-size:14px;border:1px solid var(--line)}
.warn{color:var(--warn);border-color:var(--warn)}
.end{color:var(--loss);border-color:var(--loss)}
.actions{display:flex;gap:8px;flex-wrap:wrap;margin-top:8px}
.badge{font-size:12px;padding:2px 8px;border-radius:99px;border:1px solid var(--warn);color:var(--warn);vertical-align:middle}
ol li,ul li{margin-bottom:6px}
small,.muted{color:var(--muted)}
table{width:100%;border-collapse:collapse;font-size:14px}
td,th{padding:6px;border-bottom:1px solid var(--line);text-align:left}
details{margin-top:8px}summary{cursor:pointer;color:var(--accent)}
</style></head><body>
<nav>{% if session.get('auth') %}<a href="/">Tracker</a><a href="/history">History</a><a href="/guide">User guide</a><a href="/rules">Rules</a><a href="/export.csv">Export CSV</a><a href="/settings">Settings</a><form method="post" action="/logout" style="margin-left:auto"><button type="submit" style="padding:4px 10px">Log out</button></form>{% else %}<b>Rollover Tracker</b>{% endif %}</nav>
<div class="wrap">
{% with msgs = get_flashed_messages() %}{% for m in msgs %}<div class="msg warn">{{ m }}</div>{% endfor %}{% endwith %}
{% block body %}{% endblock %}
</div></body></html>""",

"setup.html": """{% extends "base.html" %}{% block body %}
<h1>Start a new rollover</h1>
{% if blocked %}<div class="msg end">{{ blocked }}</div>{% endif %}
<form class="card" method="post" action="/new">
<div class="grid">
<div><label>Starting stake</label><input name="start" type="number" step="any" value="5000" required></div>
<div><label>Keep aside after each win (%)</label><input name="keep" type="number" step="any" value="30" required></div>
<div><label>Stop after this many wins</label><input name="stop_at" type="number" value="4" required></div>
</div>
<p><label style="display:flex;gap:8px;align-items:center;font-size:14px"><input type="checkbox" name="practice" style="width:auto"> Practice run (paper test, no real money, ignores the limits)</label></p>
<p class="muted">Suggested: 5,000 stake, 30% kept aside, stop after 4 wins. Read the <a href="/rules">rules</a> first.</p>
<button class="primary" type="submit">Start run</button>
</form>

<form class="card" method="post" action="/limits">
<h2 style="margin-top:0">Safety limits (real runs only)</h2>
<div class="grid">
<div><label>Weekly loss limit (0 = off)</label><input name="weekly_loss" type="number" step="any" value="{{ lim.weekly_loss|round|int }}"></div>
<div><label>Max real runs per month (0 = off)</label><input name="max_runs_month" type="number" value="{{ lim.max_runs_month }}"></div>
</div>
<p class="muted">Used so far: losses in the last 7 days {{ wl|money }}, runs this month {{ rm }}. Set these when you are calm, and do not raise them right after hitting one.</p>
<button type="submit">Save limits</button>
</form>{% endblock %}""",

"tracker.html": """{% extends "base.html" %}{% block body %}
<h1>Rollover Tracker {% if s.practice %}<span class="badge">PRACTICE</span>{% endif %}</h1>
<div class="card">
<div class="grid">
<div class="stat">Banked (total)<b>{{ m.bank|money }}</b></div>
<div class="stat">Withdrawn<b>{{ m.confirmed|money }}</b></div>
<div class="stat">Waiting to withdraw<b class="{{ 'l' if m.pending > 0 }}">{{ m.pending|money }}</b></div>
<div class="stat">Profit / loss<b class="{{ 'w' if m.pl >= 0 else 'l' }}">{{ '+' if m.pl >= 0 }}{{ m.pl|money }}</b></div>
<div class="stat">Wins<b>{{ m.wins }}</b></div>
<div class="stat">Next stake<b>{{ '-' if m.over else (m.stake|money) }}</b></div>
</div>
{% if m.over %}<div class="msg end">Run ended. You keep {{ m.bank|money }} banked. Do not add fresh money. Tap Finish run to save it.</div>
{% elif m.hit_target %}<div class="msg warn">You reached your stop target of {{ s.stop_at }} wins. Withdraw everything and tap Finish run.</div>
{% elif m.bank > s.start %}<div class="msg warn">Banked amount is above your original stake. Everything from here is profit.</div>{% endif %}
<p class="muted">Settings: stake {{ s.start|money }}, keep {{ s.keep|round(1) }}%, stop after {{ s.stop_at }} wins.</p>
</div>

<div class="card">
{% for r in m.rows %}
<div class="step">
<b>Step {{ loop.index }}</b> &middot; stake <b>{{ r.stake|money }}</b>
{% if r.res == 'W' %}<span class="tag w">WON</span>{% elif r.res == 'L' %}<span class="tag l">LOST</span>{% endif %}
{% if r.res %}
<div class="info">Legs {{ r.o1 }} x {{ r.o2 }} = <b>{{ '%.2f'|format(r.odds) }}</b>
{% if r.res == 'W' %} &middot; return <b>{{ r.ret|money }}</b> &middot; kept <b>{{ r.kept|money }}</b> &middot; next stake <b>{{ r.next|money }}</b>{% endif %}
{% if r.note %}<br>Note: {{ r.note }}{% endif %}</div>
{% if r.res == 'W' %}
<form method="post" action="/withdraw/{{ loop.index0 }}"><button type="submit">{{ 'Withdrawn (tap to undo)' if r.withdrawn else 'Mark ' ~ (r.kept|money) ~ ' as withdrawn' }}</button></form>
{% endif %}
{% elif not m.over and not m.hit_target %}
<form method="post" action="/result" data-stake="{{ r.stake }}" data-keep="{{ s.keep }}">
<div class="grid">
<div><label>Leg 1 odds</label><input name="o1" type="number" step="0.01" min="1.01" required></div>
<div><label>Leg 2 odds</label><input name="o2" type="number" step="0.01" min="1.01" required></div>
</div>
<div style="margin-top:8px"><label>Note (matches and why you picked them)</label><input name="note" type="text" maxlength="200"></div>
<div class="info preview">Enter both odds to see the numbers.</div>
<div class="actions">
<button class="won" name="res" value="W" type="submit">Won</button>
<button class="lost" name="res" value="L" type="submit">Lost</button>
</div>
</form>
{% endif %}
</div>
{% endfor %}
</div>

<div class="actions">
{% if m.over or m.hit_target %}
<form method="post" action="/finish"><button class="primary" type="submit">Finish run</button></form>
{% elif m.played > 0 %}
<form method="post" action="/finish" onsubmit="return confirm('End the run here and save it to history?')"><button type="submit">End run here</button></form>
{% endif %}
<form method="post" action="/undo"><button type="submit">Undo last result</button></form>
{% if m.played == 0 %}
<form method="post" action="/discard" onsubmit="return confirm('Discard this empty run?')"><button type="submit">Discard empty run</button></form>
{% endif %}
</div>

<script>
document.querySelectorAll("form[data-stake]").forEach(function(f){
  var stake=parseFloat(f.dataset.stake),keep=parseFloat(f.dataset.keep)/100;
  var p=f.querySelector(".preview");
  function upd(){
    var a=parseFloat(f.o1.value),b=parseFloat(f.o2.value);
    if(a>1&&b>1){
      var odds=a*b,ret=stake*odds,w="";
      [a,b].forEach(function(x,i){if(x<1.30||x>1.50){w+=" Leg "+(i+1)+" is outside 1.30-1.50."}});
      if(odds>2.30){w+=" Combined odds above 2.30."}
      p.innerHTML="Combined odds <b>"+odds.toFixed(2)+"</b> &middot; return if won <b>"+Math.round(ret).toLocaleString()+"</b> &middot; keep aside <b>"+Math.round(ret*keep).toLocaleString()+"</b> &middot; next stake <b>"+Math.round(ret*(1-keep)).toLocaleString()+"</b>"+(w?'<br><span class="tag l">'+w+'</span>':'');
    }else{p.textContent="Enter both odds to see the numbers."}
  }
  f.o1.addEventListener("input",upd);f.o2.addEventListener("input",upd);
});
</script>
{% endblock %}""",

"history.html": """{% extends "base.html" %}{% block body %}
<h1>History</h1>
{% for label, st in [('Real runs', real), ('Practice runs', prac)] %}
<div class="card">
<h2 style="margin-top:0">{{ label }}</h2>
<div class="grid">
<div class="stat">Runs<b>{{ st.runs }}</b></div>
<div class="stat">Net result<b class="{{ 'w' if st.net >= 0 else 'l' }}">{{ '+' if st.net >= 0 }}{{ st.net|money }}</b></div>
<div class="stat">Steps won / played<b>{{ st.won }} / {{ st.played }}</b></div>
<div class="stat">Step win rate<b>{{ st.rate|round(1) }}%</b></div>
</div>
{% if st.played >= 20 and st.rate <= 50 %}<div class="msg warn">Your step win rate is not above 50%, which is what odds of 2.00 need to break even. After the bookmaker's margin, expect to lose over time.</div>
{% elif st.played < 20 %}<p class="muted">Play at least 20 steps before reading anything into the win rate.</p>{% endif %}
</div>
{% endfor %}

{% for r, m in items %}
<div class="card">
<b>{{ r.started }}</b> {% if r.practice %}<span class="badge">PRACTICE</span>{% endif %}
&middot; <span class="tag {{ 'l' if r.outcome == 'Lost' else 'w' }}">{{ r.outcome }}</span><br>
<span class="muted">Stake {{ r.start|money }} &middot; {{ r.summary.wins }} wins in {{ r.summary.played }} steps &middot; banked {{ r.summary.bank|money }} &middot; net
<b class="{{ 'w' if r.summary.pl >= 0 else 'l' }}">{{ '+' if r.summary.pl >= 0 }}{{ r.summary.pl|money }}</b></span>
<details><summary>Steps</summary>
<table><tr><th>#</th><th>Legs</th><th>Stake</th><th>Result</th><th>Note</th></tr>
{% for row in m.rows %}<tr><td>{{ loop.index }}</td><td>{{ row.o1 }} x {{ row.o2 }}</td><td>{{ row.stake|money }}</td><td>{{ row.res }}{% if row.res == 'W' and not row.withdrawn %} (not withdrawn){% endif %}</td><td>{{ row.note }}</td></tr>{% endfor %}
</table></details>
</div>
{% else %}<p class="muted">No finished runs yet.</p>{% endfor %}
{% endblock %}""",

"login.html": """{% extends "base.html" %}{% block body %}
<h1>Log in</h1>
<form class="card" method="post" action="/login">
<div class="grid">
<div><label>Username</label><input name="username" autocomplete="username" required></div>
<div><label>Password</label><input name="password" type="password" autocomplete="current-password" required></div>
</div>
<div class="actions"><button class="primary" type="submit">Log in</button></div>
</form>{% endblock %}""",

"account.html": """{% extends "base.html" %}{% block body %}
<h1>Create your account</h1>
<form class="card" method="post" action="/create-account">
<p class="muted">First-time setup. Choose a username and a password of at least 8 characters.</p>
<div class="grid">
<div><label>Username</label><input name="username" autocomplete="username" required></div>
<div></div>
<div><label>Password</label><input name="password" type="password" autocomplete="new-password" required></div>
<div><label>Confirm password</label><input name="confirm" type="password" autocomplete="new-password" required></div>
{% if need_code %}<div><label>Setup code</label><input name="code" type="password" required></div>{% endif %}
</div>
<div class="actions"><button class="primary" type="submit">Create account</button></div>
</form>{% endblock %}""",

"settings.html": """{% extends "base.html" %}{% block body %}
<h1>Settings</h1>
<form class="card" method="post" action="/settings">
<h2 style="margin-top:0">Gmail backup</h2>
<div class="grid">
<div><label>Your Gmail address</label><input name="address" type="email" value="{{ gm.get('address', '') }}"></div>
<div><label>Gmail App Password {% if has_pw %}(saved, leave blank to keep){% endif %}</label><input name="app_password" type="password" autocomplete="new-password" placeholder="16 characters"></div>
<div><label>Send backups to (blank = same Gmail)</label><input name="to" type="email" value="{{ gm.get('to', '') }}"></div>
</div>
<p><label style="display:flex;gap:8px;align-items:center;font-size:14px"><input type="checkbox" name="auto" style="width:auto" {% if gm.get('auto') %}checked{% endif %}> Email a backup automatically after every result and when a run is finished</label></p>
<p class="muted">Last backup: {{ last }}</p>
<div class="actions"><button class="primary" type="submit">Save Gmail settings</button></div>
<details><summary>How to get an App Password</summary>
<ol>
<li>Turn on 2-Step Verification in your Google account (Security page).</li>
<li>Open myaccount.google.com/apppasswords, name it Rollover Tracker, and click Create.</li>
<li>Paste the 16-character password above. Spaces are ignored.</li>
<li>To remove Gmail backup, clear the address and save.</li>
</ol>
<p class="muted">To restore from a backup email: download rollover.json, save it into the app folder replacing the old one, and restart the app.</p>
</details>
</form>

<form class="card" method="post" action="/backup-now">
<button type="submit">Send backup now</button>
<p class="muted">Sends rollover.json and rollover_history.csv to the address above.</p>
</form>

<form class="card" method="post" action="/change-password">
<h2 style="margin-top:0">Change password</h2>
<div class="grid">
<div><label>Current password</label><input name="old" type="password" autocomplete="current-password" required></div>
<div></div>
<div><label>New password (8+ characters)</label><input name="new" type="password" autocomplete="new-password" required></div>
<div><label>Confirm new password</label><input name="confirm" type="password" autocomplete="new-password" required></div>
</div>
<div class="actions"><button type="submit">Change password</button></div>
</form>{% endblock %}""",

"guide.html": """{% extends "base.html" %}{% block body %}
<h1>User guide</h1>
<div class="card">
<h2>What this app does</h2>
<p>It tracks a rollover where every bet is a 2-game parlay. After each win it sets a fixed percentage of the return aside and rolls the rest into the next bet. It does the arithmetic, keeps your history, and enforces your safety limits.</p>

<h2>Step by step</h2>
<ol>
<li><b>Set your safety limits</b> on the start page: a weekly loss limit and a maximum number of real runs per month.</li>
<li><b>Start a run.</b> Enter your starting stake, the keep-aside percentage (suggested 30) and the number of wins at which you will stop (suggested 4). Tick <b>Practice run</b> to test with no real money.</li>
<li><b>Pick your two legs</b> on your bookmaker, from two different matches, each between 1.30 and 1.50.</li>
<li><b>Enter both odds</b> and a short note on why you picked them. The tracker shows combined odds, the return, the amount to keep aside and the next stake. It warns you if a leg breaks the rules.</li>
<li><b>Place the bet</b> with exactly the stake shown.</li>
<li><b>After the games finish</b>, tap <b>Won</b> or <b>Lost</b>.</li>
<li><b>If Won:</b> withdraw the kept amount from your betting account, then tap <b>Mark as withdrawn</b>. Banked money only counts as safe once it is withdrawn.</li>
<li><b>If Lost:</b> the run is over. Tap <b>Finish run</b> to save it to history.</li>
<li><b>Stop at your target.</b> When you reach your stop number, withdraw everything and tap <b>Finish run</b>.</li>
</ol>

<h2>Other buttons</h2>
<ul>
<li><b>Undo last result</b> fixes a wrong tap on Won or Lost.</li>
<li><b>End run here</b> saves the run as Stopped if you decide to quit early.</li>
<li><b>Discard empty run</b> only works before any result is logged, so losses cannot be hidden.</li>
<li><b>Export CSV</b> (top menu) downloads every step of every finished run.</li>
</ul>

<h2>Reading the numbers</h2>
<ul>
<li><b>Banked (total):</b> everything set aside so far.</li>
<li><b>Withdrawn:</b> the part you have actually moved out of the betting account.</li>
<li><b>Waiting to withdraw:</b> banked but not yet moved out. Clear this to zero.</li>
<li><b>Profit / loss:</b> banked plus the live stake, minus your starting stake. After a loss it is banked minus the starting stake.</li>
<li><b>Step win rate</b> (History page): to break even at odds of 2.00 you must win more than 50% of steps. Most bettors win less after the bookmaker's margin.</li>
</ul>

<h2>Practice mode</h2>
<p>Run 20 or more practice steps with the picks you would really make, and check the step win rate in History before using real money. Practice runs do not count toward your limits.</p>
</div>{% endblock %}""",

"rules.html": """{% extends "base.html" %}{% block body %}
<h1>Rules</h1>
<div class="card">
<h2>Money rules</h2>
<ol>
<li>Only stake money you can afford to lose completely. Treat the starting stake as already spent.</li>
<li>Never add fresh money to a run, especially after a loss.</li>
<li>Withdraw the kept-aside amount after every win and mark it as withdrawn. Banked money never goes back into betting.</li>
<li>Set the weekly loss limit and monthly run limit when you are calm. Do not raise them right after hitting one.</li>
</ol>

<h2>Bet rules</h2>
<ol>
<li>Every bet is a 2-leg parlay. Never use 3 or more legs.</li>
<li>Each leg should have odds between 1.30 and 1.50, and combined odds should stay at or below 2.30.</li>
<li>The two legs must come from different matches.</li>
<li>Bet only when you have a real reason for both legs, and write it in the note. If you cannot find two good legs, skip the step.</li>
<li>Stake exactly what the tracker shows. Do not round up or "boost" a stake.</li>
</ol>

<h2>Stopping rules</h2>
<ol>
<li>A loss ends the run. Do not chase it.</li>
<li>When you hit your stop target (suggested 4 wins), withdraw everything and stop.</li>
<li>Do not raise the stop target in the middle of a run because you feel on a roll.</li>
<li>Test with practice runs first. If your practice step win rate is not above 50% after 20 or more steps, do not use real money.</li>
</ol>

<h2>Honest expectations</h2>
<ul>
<li>With 2-leg parlays, one step wins roughly 45% of the time, so most runs end within 1 to 2 steps.</li>
<li>The bookmaker's margin works against you over time. This is entertainment spending, not income.</li>
<li>If betting feels hard to stop, you are betting money you need, or you are chasing losses, take a break and talk to someone you trust.</li>
</ul>
</div>{% endblock %}""",
}

app.jinja_loader = DictLoader(TEMPLATES)

if __name__ == "__main__":
    app.run(host="127.0.0.1", port=5000, debug=False)
