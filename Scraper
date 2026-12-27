"""
CREX Live Cricket Scoreboard Scraper (Auto Score + Real Player Photos + Over Balls)
Polls every 2 seconds using Playwright headless Chromium.
Run: python scraper.py
Then open: http://localhost:5000
"""
import re
import threading
import time
from flask import Flask, jsonify, request, send_from_directory
from flask_cors import CORS
from bs4 import BeautifulSoup

try:
    from playwright.sync_api import sync_playwright
    PLAYWRIGHT_OK = True
except ImportError:
    PLAYWRIGHT_OK = False

app = Flask(__name__, static_folder=".")
CORS(app)

CONFIG = {
    "crex_url": "https://crex.live/scoreboard/REPLACE_WITH_YOUR_MATCH_URL",
    "poll_seconds": 1,
}

LATEST_DATA = {
    "liveLabel": "LIVE",
    "centerStatus": "WAITING FOR CREX LINK",
    "stripStatus": "Paste CREX link in UI or edit scraper.py",
    "crr": "0.00",
    "pship": "0(0)",
    "rrr": "--",
    "nextBat": "--",
    "lastWkt": "--",
    "overLabel": "OVER 1:",
    "overBalls": [],
    "overRunsText": "",
    "lastEvent": "",
    "playerPhotos": {},
    "battingRows": [],
    "bowlingRows": [],
    "xi": {},
    "team1": {
        "name": "TEAM A", "short": "TEAM A", "abbr": "TA",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "0.0", "logoUrl": "",
    },
    "team2": {
        "name": "TEAM B", "short": "TEAM B", "abbr": "TB",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "0.0", "logoUrl": "",
    },
    "bat1": {"name": "BATSMAN 1", "runs": 0, "balls": 0, "fours": 0, "sixes": 0, "sr": "0.00", "striker": False, "photoUrl": ""},
    "bat2": {"name": "BATSMAN 2", "runs": 0, "balls": 0, "fours": 0, "sixes": 0, "sr": "0.00", "striker": True, "photoUrl": ""},
    "bowler": {"name": "BOWLER", "wickets": 0, "runs": 0, "balls": 0, "oversText": "0.0", "eco": "0.00", "photoUrl": ""},
    "source_url": CONFIG["crex_url"],
    "updated_at": "",
}


def abs_img_url(src):
    if not src:
        return ""
    src = src.strip()
    if src.startswith("http"):
        return src
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("/"):
        return "https://crex.live" + src
    return ""


def parse_score_tuple(text):
    m = re.search(r"(\d+)\s*[-/]\s*(\d+)\s*\(?([\d.]+)?\)?", text or "")
    if not m:
        return 0, 0, "0.0"
    return int(m.group(1)), int(m.group(2)), (m.group(3) or "0.0")


def overs_to_balls(overs_text):
    try:
        parts = str(overs_text).split(".")
        return int(parts[0]) * 6 + (int(parts[1]) if len(parts) > 1 else 0)
    except Exception:
        return 0


def parse_crex_html(html):
    soup = BeautifulSoup(html, "html.parser")
    data = {k: (dict(v) if isinstance(v, dict) else list(v) if isinstance(v, list) else v) for k, v in LATEST_DATA.items()}
    text_all = soup.get_text(" ", strip=True)

    # 1. Team logos & names/scores
    team_name_els = soup.select(".team-name, .live-score-card .name, .team-header span")
    score_els = soup.select(".runs, .team-score, .live-score-card .score")
    logo_els = soup.select(".team-logo img, .team-flag img, .live-score-card img.team-img")

    for i, key in enumerate(("team1", "team2")):
        if len(team_name_els) > i:
            nm = team_name_els[i].get_text(strip=True).upper()
            if nm:
                data[key]["name"] = nm
                data[key]["short"] = nm.split()[0][:10]
                data[key]["abbr"] = "".join(w[0] for w in nm.split()[:2]).upper()
        if len(score_els) > i:
            r, w, ov = parse_score_tuple(score_els[i].get_text(" ", strip=True))
            data[key]["runs"], data[key]["wickets"], data[key]["oversText"] = r, w, ov
            data[key]["balls"] = overs_to_balls(ov)
        if len(logo_els) > i:
            lurl = abs_img_url(logo_els[i].get("src") or logo_els[i].get("data-src"))
            if lurl:
                data[key]["logoUrl"] = lurl

    # 2. Match status & center text
    status_el = soup.select_one(".result-box, .final-result, .match-status, .comment-text")
    if status_el:
        st = status_el.get_text(" ", strip=True)
        if st:
            data["centerStatus"] = st.upper()
            data["stripStatus"] = st

    # 3. CRR / RRR / P'SHIP / Next Batsman / Last Wicket
    crr_m = re.search(r"CRR[:\s]+([\d.]+)", text_all, re.I)
    if crr_m:
        data["crr"] = crr_m.group(1)
    rrr_m = re.search(r"RRR[:\s]+([\d.]+|--)", text_all, re.I)
    if rrr_m:
        data["rrr"] = rrr_m.group(1)
    ps_m = re.search(r"P['’]?\s*SHIP[:\s]+([\d]+\s*\(\d+\))", text_all, re.I)
    if ps_m:
        data["pship"] = ps_m.group(1).replace(" ", "")
    lw_el = soup.select_one(".last-wicket, .fall-of-wicket")
    if lw_el:
        data["lastWkt"] = lw_el.get_text(" ", strip=True).replace("Last Wicket:", "").strip().upper()
    nb_el = soup.select_one(".next-batsman, .yet-to-bat-name")
    if nb_el:
        data["nextBat"] = nb_el.get_text(" ", strip=True).upper()

    # 4. Harvest ALL real player photos visible anywhere on the CREX page
    photos = dict(data.get("playerPhotos", {}))
    for card in soup.select(".batsmen-info-wrapper, .bowler-info-wrapper, .live-batsman-row, .live-bowler-row, .playingxi-card, .player-card, .squad-player"):
        nm_el = card.select_one(".batsmen-name, .bowler-name, .player-name, .p-name, .name")
        img_el = card.select_one("img")
        if nm_el and img_el:
            nm = nm_el.get_text(strip=True).replace("*", "").strip().upper()
            url = abs_img_url(img_el.get("src") or img_el.get("data-src"))
            if nm and url and "placeholder" not in url.lower():
                photos[nm] = url
    data["playerPhotos"] = photos

    # 5. Live 2 Batsmen (with real photo + 4s/6s/SR)
    bat_rows = soup.select(".batsmen-partnership .batsmen-info-wrapper, .live-batsman-row")
    for idx, row in enumerate(bat_rows[:2]):
        target = data["bat1"] if idx == 0 else data["bat2"]
        name_el = row.select_one(".batsmen-name, .player-name, .p-name")
        stat_el = row.select_one(".batsmen-score, .player-score")
        img_el = row.select_one("img")
        row_txt = row.get_text(" ", strip=True)
        if name_el:
            nm = name_el.get_text(strip=True)
            target["striker"] = "*" in nm
            target["name"] = nm.replace("*", "").strip().upper()
        if stat_el:
            m = re.search(r"(\d+)\s*\((\d+)\)", stat_el.get_text(" ", strip=True))
            if m:
                r, b = int(m.group(1)), int(m.group(2))
                target["runs"], target["balls"] = r, b
                target["sr"] = f"{(r / b * 100):.2f}" if b > 0 else "0.00"
        m4 = re.search(r"4s?[:\s]+(\d+)", row_txt, re.I)
        m6 = re.search(r"6s?[:\s]+(\d+)", row_txt, re.I)
        if m4: target["fours"] = int(m4.group(1))
        if m6: target["sixes"] = int(m6.group(1))
        if img_el:
            purl = abs_img_url(img_el.get("src") or img_el.get("data-src"))
            if purl:
                target["photoUrl"] = purl

    # 6. Live Bowler (with real photo + Economy)
    bowl_el = soup.select_one(".bowler-info-wrapper, .live-bowler-row")
    if bowl_el:
        nm_el = bowl_el.select_one(".bowler-name, .player-name, .p-name")
        st_el = bowl_el.select_one(".bowler-score, .player-score")
        img_el = bowl_el.select_one("img")
        if nm_el:
            data["bowler"]["name"] = nm_el.get_text(strip=True).upper()
        if st_el:
            r, w, ov = parse_score_tuple(st_el.get_text(" ", strip=True))
            data["bowler"]["wickets"], data["bowler"]["runs"], data["bowler"]["oversText"] = w, r, ov
            b = overs_to_balls(ov)
            data["bowler"]["balls"] = b
            data["bowler"]["eco"] = f"{(r / (b / 6)):.2f}" if b > 0 else "0.00"
        if img_el:
            purl = abs_img_url(img_el.get("src") or img_el.get("data-src"))
            if purl:
                data["bowler"]["photoUrl"] = purl

    # 7. Current Over Balls + auto event trigger (4 / 6 / W)
    ball_els = soup.select(".over-ball, .over-balls .ball, .recent-balls .ball")
    if ball_els:
        balls = [el.get_text(strip=True).upper() for el in ball_els[-6:] if el.get_text(strip=True)]
        if balls:
            data["overBalls"] = balls
            last_b = balls[-1]
            if last_b == "4":
                data["lastEvent"] = "four"
            elif last_b == "6":
                data["lastEvent"] = "six"
            elif "W" in last_b and "WD" not in last_b:
                data["lastEvent"] = "out"
            else:
                data["lastEvent"] = ""


    # 8. Live Scorecard rows (Batting & Bowling tables if visible on CREX tab)
    bat_table_rows = []
    bowl_table_rows = []
    for tr in soup.select("table tr"):
        tds = [td.get_text(" ", strip=True) for td in tr.select("td")]
        if len(tds) >= 5 and re.match(r"^[\d.]+$", tds[1] or ""):
            # Looks like bowling row: Bowler | O | M | R | W | ER
            bowl_table_rows.append([tds[0], tds[1], tds[2], tds[3], tds[4], tds[5] if len(tds) > 5 else "--"])
        elif len(tds) >= 3 and re.search(r"\d+", tds[2] or "") and "BATTER" not in tds[0].upper():
            is_not_out = "not out" in (tds[1] or "").lower()
            bat_table_rows.append([tds[0], "NOT OUT" if is_not_out else (tds[1] or ""), "", tds[2], is_not_out])
    if bat_table_rows:
        data["battingRows"] = bat_table_rows[:11]
    if bowl_table_rows:
        data["bowlingRows"] = bowl_table_rows[:8]

    # 9. Over runs summary label
    ov_sum = re.search(r"OVER\s*(\d+)", text_all, re.I)
    if ov_sum:
        data["overLabel"] = f"OVER {ov_sum.group(1)}:"
    if data.get("overBalls"):
        total_ov_runs = 0
        for b in data["overBalls"]:
            m = re.match(r"^(\d+)", str(b))
            if m:
                total_ov_runs += int(m.group(1))
        data["overRunsText"] = f"= {total_ov_runs} RUNS"


    # 10. Harvest Playing XI names + photos if visible
    xi_cards = soup.select(".playingxi-card, .squad-player, .player-card")
    if xi_cards:
        xi_list = []
        for card in xi_cards[:22]:
            nm_el = card.select_one(".player-name, .p-name, .name")
            role_el = card.select_one(".player-role, .role, .p-role")
            img_el = card.select_one("img")
            if nm_el:
                nm = nm_el.get_text(strip=True).replace("*", "").strip()
                role_txt = (role_el.get_text(strip=True).upper() if role_el else "BAT")
                role = "BOWL" if "BOWL" in role_txt else ("AR" if "ALL" in role_txt or "AR" in role_txt else "BAT")
                purl = abs_img_url((img_el.get("src") or img_el.get("data-src")) if img_el else "")
                if nm:
                    xi_list.append({"name": nm, "role": role, "photoUrl": purl})
        if xi_list:
            t1_key = data["team1"]["abbr"] or "IND"
            t2_key = data["team2"]["abbr"] or "NZ"
            data["xi"] = {t1_key: xi_list[:11], t2_key: xi_list[11:22]}

    data["source_url"] = CONFIG["crex_url"]
    data["updated_at"] = time.strftime("%H:%M:%S")
    return data


def scraper_loop():
    if not PLAYWRIGHT_OK:
        print("[WARN] Playwright not installed. Run: pip install playwright && playwright install chromium")
        return
    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        page = browser.new_page()
        loaded_url = None
        while True:
            url = CONFIG["crex_url"]
            if "REPLACE_WITH_YOUR_MATCH_URL" in url:
                time.sleep(2)
                continue
            try:
                if loaded_url != url:
                    print(f"[INFO] Loading {url}")
                    page.goto(url, wait_until="domcontentloaded", timeout=30000)
                    loaded_url = url
                    time.sleep(2.5)
                html = page.content()
                LATEST_DATA.update(parse_crex_html(html))
            except Exception as exc:
                print(f"[ERR] Scrape failed: {exc}")
            time.sleep(CONFIG["poll_seconds"])


@app.route("/")
def serve_overlay():
    return send_from_directory(".", "index.html")


@app.route("/api/score")
def get_score():
    return jsonify(LATEST_DATA)


@app.route("/api/set_url", methods=["POST"])
def set_url():
    body = request.get_json(silent=True) or {}
    url = body.get("url", "").strip()
    if not url.startswith("http"):
        return jsonify({"ok": False, "error": "Provide valid https://crex.live/... URL"}), 400
    CONFIG["crex_url"] = url
    return jsonify({"ok": True, "url": url})


if __name__ == "__main__":
    threading.Thread(target=scraper_loop, daemon=True).start()
    print("[INFO] Auto-sync CREX server running on http://localhost:5000 (every 1s)")
    app.run(host="0.0.0.0", port=5000, debug=False)
