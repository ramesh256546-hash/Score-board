"""
CREX Live Cricket Scoreboard Scraper (Auto Score + Flags + Playing XI + Real Photos + Over Balls + Run Graph)
Polls every 1 second using Playwright headless Chromium.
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

# Store cumulative score snapshots for live Run Graph (worm + over-by-over bars)
RUN_GRAPH_HISTORY = {
    "match_sig": "",
    "team1_overs": [],   # [{"over": 1, "runs": 8, "cum": 8}, ...]
    "team2_overs": [],
    "last_t1_ov": -1,
    "last_t1_runs": 0,
    "last_t1_wkts": 0,
    "last_t2_ov": -1,
    "last_t2_runs": 0,
    "last_t2_wkts": 0,
}

JUNK_WORDS = {
    "M", "C", "C:", "VC", "W", "O", "R", "B", "SR", "ECO", "ER", "BALL", "OVER",
    "LIVE", "CRICKET", "SCORE", "MATCH", "VS", "V", "IN", "AT", "BY", "ON", "TO",
    "4S", "6S", "DOT", "NO", "OUT", "YET", "TO BAT", "BAT", "BOWL", "RR", "CRR", "RRR",
}

LATEST_DATA = {
    "liveLabel": "LIVE",
    "centerStatus": "WAITING FOR CREX LINK",
    "stripStatus": "",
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
    "playerStats": {},
    "battingRows": [],
    "bowlingRows": [],
    "xi": {},
    "runGraph": {"team1": [], "team2": []},
    "team1": {
        "name": "TEAM A", "short": "TEAM A", "abbr": "TA",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "0.0", "logoUrl": "",
    },
    "innings": 1,
    "target": "",
    "team2": {
        "name": "TEAM B", "short": "TEAM B", "abbr": "TB",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "0.0", "logoUrl": "",
        "displayScore": "YET TO BAT", "displayOv": "",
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
    if src.startswith("data:image/svg") or "placeholder" in src.lower() or "default" in src.lower() and "avatar" in src.lower():
        return ""
    if src.startswith("http"):
        return src
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("/"):
        return "https://crex.live" + src
    return ""


def clean_team_name(raw):
    if not raw:
        return ""
    txt = re.sub(r"\s+", " ", raw).strip().upper()
    txt = re.sub(r"[^A-Z0-9\s\-&]", "", txt).strip()
    if not txt or len(txt) < 2 or txt in JUNK_WORDS:
        return ""
    if txt.endswith(" W") or len(txt) <= 4:
        return txt
    return txt


def make_abbr(name):
    nm = clean_team_name(name)
    if not nm:
        return "TM"
    parts = nm.split()
    if len(parts) == 1:
        return parts[0][:4].upper()
    return "".join(w[0] for w in parts[:3]).upper()


def parse_score_tuple(text):
    m = re.search(r"(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(?([\d.]+)?\)?", text or "")
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), (m.group(3) or "0.0")


def parse_bowl_figure(text):
    # Matches "1-24 (3.0)" or "2/18 4.0" or "0-12 (2)"
    m = re.search(r"(\d{1,2})\s*[-/]\s*(\d{1,3})\s*\(?([\d.]+)\)?", text or "")
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), m.group(3)


def overs_to_balls(overs_text):
    try:
        parts = str(overs_text).split(".")
        return int(parts[0]) * 6 + (int(parts[1]) if len(parts) > 1 else 0)
    except Exception:
        return 0


def is_valid_player_name(nm):
    if not nm:
        return False
    u = nm.strip().upper()
    if len(u) < 3 or len(u) > 30:
        return False
    if u in JUNK_WORDS or re.fullmatch(r"[\d\s\-/.()*]+", u):
        return False
    if any(k in u for k in ("BATTER", "BOWLER", "EXTRAS", "TOTAL", "YET TO BAT", "FALL OF")):
        return False
    return True


def update_run_graph(team_key, runs, overs_text, wickets=0):
    try:
        ov_int = int(float(overs_text))
    except Exception:
        return
    if ov_int <= 0 and runs <= 0:
        return
    tag = "t1" if team_key == "team1" else "t2"
    arr = RUN_GRAPH_HISTORY[f"{team_key}_overs"]
    last_ov_key = f"last_{tag}_ov"
    last_r_key = f"last_{tag}_runs"
    last_w_key = f"last_{tag}_wkts"
    prev_ov = RUN_GRAPH_HISTORY[last_ov_key]
    prev_r = RUN_GRAPH_HISTORY[last_r_key]
    prev_w = RUN_GRAPH_HISTORY[last_w_key]
    w_diff = max(0, int(wickets) - int(prev_w)) if prev_ov >= 0 else 0

    if ov_int > prev_ov:
        diff = max(0, runs - prev_r) if prev_ov >= 0 else runs
        if ov_int - prev_ov > 1 and prev_ov >= 0:
            gap = ov_int - prev_ov
            per = round(diff / gap)
            for k in range(prev_ov + 1, ov_int + 1):
                cum = runs if k == ov_int else prev_r + per * (k - prev_ov)
                arr.append({"over": k, "runs": per, "cum": cum, "wkts": (w_diff if k == ov_int else 0)})
        else:
            arr.append({"over": ov_int, "runs": diff, "cum": runs, "wkts": w_diff})
        RUN_GRAPH_HISTORY[last_ov_key] = ov_int
        RUN_GRAPH_HISTORY[last_r_key] = runs
        RUN_GRAPH_HISTORY[last_w_key] = int(wickets)
    elif ov_int == prev_ov and arr:
        if runs >= prev_r:
            arr[-1]["cum"] = runs
            arr[-1]["runs"] = max(0, runs - arr[-2]["cum"]) if len(arr) >= 2 else runs
            RUN_GRAPH_HISTORY[last_r_key] = runs
        if int(wickets) > int(prev_w):
            arr[-1]["wkts"] = arr[-1].get("wkts", 0) + (int(wickets) - int(prev_w))
            RUN_GRAPH_HISTORY[last_w_key] = int(wickets)

    if len(arr) > 50:
        del arr[:-50]


def parse_crex_html(html, url=""):
    soup = BeautifulSoup(html, "html.parser")
    data = {
        k: (dict(v) if isinstance(v, dict) else list(v) if isinstance(v, list) else v)
        for k, v in LATEST_DATA.items()
    }
    text_all = soup.get_text(" ", strip=True)

    # Reset run graph if user switched to a different match URL
    if url and RUN_GRAPH_HISTORY["match_sig"] != url:
        RUN_GRAPH_HISTORY.update({
            "match_sig": url,
            "team1_overs": [],
            "team2_overs": [],
            "last_t1_ov": -1,
            "last_t1_runs": 0,
            "last_t1_wkts": 0,
            "last_t2_ov": -1,
            "last_t2_runs": 0,
            "last_t2_wkts": 0,
        })

    # 1. Extract Team Names cleanly from <title>, og:title, or CREX headings first
    title_candidates = []
    if soup.title and soup.title.string:
        title_candidates.append(soup.title.string)
    og = soup.select_one('meta[property="og:title"]')
    if og and og.get("content"):
        title_candidates.append(og.get("content"))
    for h in soup.select("h1, .match-name, .match-title"):
        title_candidates.append(h.get_text(" ", strip=True))

    t1_name_found, t2_name_found = "", ""
    for cand in title_candidates:
        m = re.search(r"([A-Za-z][A-Za-z0-9\s\-&]{1,22}?)\s+vs?\s+([A-Za-z][A-Za-z0-9\s\-&]{1,22}?)(?:\s*[,|\-•]|\s+\d|\s+LIVE|\s+Match|$)", cand, re.I)
        if m:
            c1, c2 = clean_team_name(m.group(1)), clean_team_name(m.group(2))
            if c1 and c2 and c1 != c2:
                t1_name_found, t2_name_found = c1, c2
                break

    # Fallback to CREX team name DOM elements (strictly filtered!)
    if not (t1_name_found and t2_name_found):
        dom_names = []
        for el in soup.select(".team-name, .live-score-card .name, .team-title, .innings-team-name, .t-name"):
            nm = clean_team_name(el.get_text(" ", strip=True))
            if nm and nm not in dom_names:
                dom_names.append(nm)
            if len(dom_names) >= 2:
                break
        if len(dom_names) >= 1 and not t1_name_found:
            t1_name_found = dom_names[0]
        if len(dom_names) >= 2 and not t2_name_found:
            t2_name_found = dom_names[1]

    if t1_name_found:
        data["team1"]["name"] = t1_name_found
        data["team1"]["short"] = t1_name_found[:10]
        data["team1"]["abbr"] = make_abbr(t1_name_found)
    if t2_name_found:
        data["team2"]["name"] = t2_name_found
        data["team2"]["short"] = t2_name_found[:10]
        data["team2"]["abbr"] = make_abbr(t2_name_found)

    # 2. Extract Unique Team Scores (never blindly duplicate team1 score onto team2!)
    found_scores = []
    seen_sig = set()
    for el in soup.select(".runs, .team-score, .live-score-card .score, .team-innings-score, .f-runs"):
        parsed = parse_score_tuple(el.get_text(" ", strip=True))
        if parsed:
            sig = f"{parsed[0]}-{parsed[1]}-{parsed[2]}"
            if sig not in seen_sig:
                seen_sig.add(sig)
                found_scores.append(parsed)
        if len(found_scores) >= 2:
            break

    # Fallback: search header text for unique score tuples like "145-3 (16.2)"
    if not found_scores:
        for m in re.finditer(r"\b(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(\s*([\d.]+)\s*\)", text_all[:1800]):
            parsed = (int(m.group(1)), int(m.group(2)), m.group(3))
            sig = f"{parsed[0]}-{parsed[1]}-{parsed[2]}"
            if sig not in seen_sig:
                seen_sig.add(sig)
                found_scores.append(parsed)
            if len(found_scores) >= 2:
                break

    if len(found_scores) >= 1:
        r, w, ov = found_scores[0]
        data["team1"]["runs"], data["team1"]["wickets"], data["team1"]["oversText"] = r, w, ov
        data["team1"]["balls"] = overs_to_balls(ov)
        update_run_graph("team1", r, ov, w)

    # Detect target from page text (e.g., "Target: 168" or "need 42 runs from 30 balls")
    target_val = ""
    tm = re.search(r"TARGET[:\s]+(\d{1,3})", text_all, re.I)
    if tm:
        target_val = tm.group(1)
    elif len(found_scores) >= 1:
        nm = re.search(r"need\s+(\d{1,3})\s+runs?", text_all, re.I)
        if nm:
            target_val = str(found_scores[0][0] + int(nm.group(1)))
    data["target"] = target_val

    t1_sig = f"{data['team1']['runs']}-{data['team1']['wickets']}-{data['team1']['oversText']}"
    if len(found_scores) >= 2 and f"{found_scores[1][0]}-{found_scores[1][1]}-{found_scores[1][2]}" != t1_sig:
        # 2nd innings active: left box = batting/chasing team, right RED box = 1st innings team score with wickets
        data["innings"] = 2
        r, w, ov = found_scores[1]
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"] = r, w, ov
        data["team2"]["balls"] = overs_to_balls(ov)
        data["team2"]["displayScore"] = f"{r}-{w}"
        data["team2"]["displayOv"] = f"({ov})"
        update_run_graph("team2", r, ov, w)
    else:
        # 1st innings active: right RED box = 2nd innings team name + YET TO BAT
        data["innings"] = 1
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"], data["team2"]["balls"] = 0, 0, "0.0", 0
        data["team2"]["displayScore"] = "YET TO BAT"
        data["team2"]["displayOv"] = "" 

    # 3. Extract Team Flag / Logo URLs (broad match for CREX CDN team images)
    logo_urls = []
    for img in soup.select(".team-logo img, .team-flag img, .live-score-card img, img[class*='team'], img[class*='flag'], img[alt*='flag' i], img[src*='team' i], img[src*='flag' i]"):
        src = abs_img_url(img.get("src") or img.get("data-src") or img.get("ng-src"))
        if src and src not in logo_urls and "player" not in src.lower():
            logo_urls.append(src)
        if len(logo_urls) >= 2:
            break
    if len(logo_urls) >= 1:
        data["team1"]["logoUrl"] = logo_urls[0]
    if len(logo_urls) >= 2:
        data["team2"]["logoUrl"] = logo_urls[1]

    # 4. Match Status (ignore junk "BALL" / "LIVE")
    status_candidates = []
    for el in soup.select(".result-box, .final-result, .match-status, .toss-text, .need-text, .match-info"):
        st = re.sub(r"\s+", " ", el.get_text(" ", strip=True))
        if st and st.upper() not in JUNK_WORDS and len(st) >= 4:
            status_candidates.append(st)

    # Prefer sentences mentioning need/lead/won/opt/trail/stumps/drinks/inning
    preferred = [s for s in status_candidates if re.search(r"need|lead|won|opt|trail|stump|drink|inning|lunch|tea|delay|rain", s, re.I)]
    best_status = preferred[0] if preferred else (status_candidates[0] if status_candidates else "")
    if best_status:
        data["stripStatus"] = best_status[:64].upper()
        data["centerStatus"] = best_status[:22].upper()
    else:
        data["stripStatus"] = f"{data['team1']['abbr']} VS {data['team2']['abbr']} LIVE"
        data["centerStatus"] = "LIVE MATCH"

    # 5. CRR / RRR / P'SHIP / Next Batsman / Last Wicket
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
        lw_txt = re.sub(r"Last\s*Wicket[:\s]*", "", lw_el.get_text(" ", strip=True), flags=re.I).strip().upper()
        if lw_txt and lw_txt not in JUNK_WORDS:
            data["lastWkt"] = lw_txt
    nb_el = soup.select_one(".next-batsman, .yet-to-bat-name")
    if nb_el:
        nb_txt = nb_el.get_text(" ", strip=True).upper()
        if nb_txt and nb_txt not in JUNK_WORDS:
            data["nextBat"] = nb_txt

    # 6. Harvest ALL real player photos anywhere on the CREX page
    photos = dict(data.get("playerPhotos", {}))
    for card in soup.select(".batsmen-info-wrapper, .bowler-info-wrapper, .live-batsman-row, .live-bowler-row, .playingxi-card, .player-card, .squad-player, .batsmen-partnership > div, [class*='player-row']"):
        nm_el = card.select_one(".batsmen-name, .bowler-name, .player-name, .p-name, .name, a")
        img_el = card.select_one("img")
        if nm_el and img_el:
            nm = nm_el.get_text(" ", strip=True).replace("*", "").strip().upper()
            url_img = abs_img_url(img_el.get("src") or img_el.get("data-src") or img_el.get("ng-src"))
            if is_valid_player_name(nm) and url_img and "flag" not in url_img.lower() and "team" not in url_img.lower():
                photos[nm] = url_img
    data["playerPhotos"] = photos

    # 7. Live 2 Batsmen (name, runs, balls, 4s, 6s, SR, photo)
    bat_rows = soup.select(".batsmen-partnership .batsmen-info-wrapper, .live-batsman-row, .batsmen-info-wrapper")
    valid_bats = []
    for row in bat_rows:
        name_el = row.select_one(".batsmen-name, .player-name, .p-name, .name")
        if not name_el:
            continue
        raw_nm = name_el.get_text(" ", strip=True)
        nm_clean = raw_nm.replace("*", "").strip().upper()
        if not is_valid_player_name(nm_clean):
            continue
        if any(b["name"] == nm_clean for b in valid_bats):
            continue
        stat_el = row.select_one(".batsmen-score, .player-score, .score")
        img_el = row.select_one("img")
        row_txt = row.get_text(" ", strip=True)
        r, b, sr, fours, sixes = 0, 0, "0.00", 0, 0
        m = re.search(r"(\d{1,3})\s*\((\d{1,3})\)", (stat_el.get_text(" ", strip=True) if stat_el else row_txt))
        if m:
            r, b = int(m.group(1)), int(m.group(2))
            sr = f"{(r / b * 100):.2f}" if b > 0 else "0.00"
        m4 = re.search(r"4s?[:\s]+(\d+)", row_txt, re.I)
        m6 = re.search(r"6s?[:\s]+(\d+)", row_txt, re.I)
        if m4:
            fours = int(m4.group(1))
        if m6:
            sixes = int(m6.group(1))
        purl = abs_img_url((img_el.get("src") or img_el.get("data-src")) if img_el else "") or photos.get(nm_clean, "")
        valid_bats.append({
            "name": nm_clean, "runs": r, "balls": b, "fours": fours, "sixes": sixes,
            "sr": sr, "striker": "*" in raw_nm, "photoUrl": purl,
        })
        if len(valid_bats) >= 2:
            break

    if len(valid_bats) >= 1:
        data["bat1"] = valid_bats[0]
    if len(valid_bats) >= 2:
        data["bat2"] = valid_bats[1]

    # 8. Live Bowler (broader selector + figure regex fallback)
    bowl_candidates = soup.select(".bowler-info-wrapper, .live-bowler-row, .bowler-row, [class*='bowler']")
    for b_el in bowl_candidates:
        nm_el = b_el.select_one(".bowler-name, .player-name, .p-name, .name, a")
        if not nm_el:
            continue
        nm = nm_el.get_text(" ", strip=True).replace("*", "").strip().upper()
        if not is_valid_player_name(nm):
            continue
        if nm in (data["bat1"]["name"], data["bat2"]["name"]):
            continue
        txt = b_el.get_text(" ", strip=True)
        fig = parse_bowl_figure(txt)
        img_el = b_el.select_one("img")
        purl = abs_img_url((img_el.get("src") or img_el.get("data-src")) if img_el else "") or photos.get(nm, "")
        w, r, ov = fig if fig else (0, 0, "0.0")
        b = overs_to_balls(ov)
        data["bowler"] = {
            "name": nm, "wickets": w, "runs": r, "balls": b, "oversText": ov,
            "eco": f"{(r / (b / 6)):.2f}" if b > 0 else "0.00", "photoUrl": purl,
        }
        break

    # 9. Current Over Balls + auto event trigger (4 / 6 / W)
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

    # 10. Over runs summary label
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

    # 11. Live Scorecard rows (Batting & Bowling tables if visible)
    bat_table_rows = []
    bowl_table_rows = []
    for tr in soup.select("table tr"):
        tds = [td.get_text(" ", strip=True) for td in tr.select("td")]
        if len(tds) >= 5 and re.match(r"^[\d.]+$", tds[1] or ""):
            bowl_table_rows.append([tds[0], tds[1], tds[2], tds[3], tds[4], tds[5] if len(tds) > 5 else "--"])
        elif len(tds) >= 3 and re.search(r"\d+", tds[2] or "") and "BATTER" not in tds[0].upper():
            is_not_out = "not out" in (tds[1] or "").lower()
            bat_table_rows.append([tds[0], "NOT OUT" if is_not_out else (tds[1] or ""), "", tds[2], is_not_out])
    if bat_table_rows:
        data["battingRows"] = bat_table_rows[:11]
    if bowl_table_rows:
        data["bowlingRows"] = bowl_table_rows[:8]

    # 12. Harvest Playing XI names + roles + photos (from XI cards OR fallback to Scorecard batters/bowlers)
    xi_list = []
    for card in soup.select(".playingxi-card, .squad-player, .player-card, [class*='playing-xi'] [class*='player']"):
        nm_el = card.select_one(".player-name, .p-name, .name, a")
        role_el = card.select_one(".player-role, .role, .p-role")
        img_el = card.select_one("img")
        if nm_el:
            nm = nm_el.get_text(" ", strip=True).replace("*", "").strip()
            if is_valid_player_name(nm) and not any(x["name"].upper() == nm.upper() for x in xi_list):
                role_txt = (role_el.get_text(strip=True).upper() if role_el else "BAT")
                role = "BOWL" if "BOWL" in role_txt else ("AR" if "ALL" in role_txt or "AR" in role_txt else "BAT")
                purl = abs_img_url((img_el.get("src") or img_el.get("data-src")) if img_el else "") or photos.get(nm.upper(), "")
                card_txt = card.get_text(" ", strip=True)
                m_mat = re.search(r"\bM(?:at(?:ches)?)?[:\s]+(\d+)", card_txt, re.I)
                m_run = re.search(r"\bR(?:uns)?[:\s]+(\d+)", card_txt, re.I)
                m_avg = re.search(r"\bAv(?:g|erage)?[:\s]+([\d.]+)", card_txt, re.I)
                m_sr  = re.search(r"\bSR[:\s]+([\d.]+)", card_txt, re.I)
                m_wkt = re.search(r"\bW(?:kts?|ickets?)?[:\s]+(\d+)", card_txt, re.I)
                m_eco = re.search(r"\bEc(?:on|o)?[:\s]+([\d.]+)", card_txt, re.I)
                p_stats = {
                    "matches": m_mat.group(1) if m_mat else "--",
                    "runs": m_run.group(1) if m_run else "--",
                    "avg": m_avg.group(1) if m_avg else "--",
                    "sr": m_sr.group(1) if m_sr else "--",
                    "wkts": m_wkt.group(1) if m_wkt else "--",
                    "eco": m_eco.group(1) if m_eco else "--",
                }
                if any(v != "--" for v in p_stats.values()):
                    data["playerStats"][nm.upper()] = p_stats
                xi_list.append({"name": nm, "role": role, "photoUrl": purl, "stats": p_stats})
        if len(xi_list) >= 22:
            break

    # Fallback: build XI list from live batsmen + scorecard + bowler if Playing XI tab isn't open
    if not xi_list:
        fallback_seen = set()
        t1_xi, t2_xi = [], []
        for b in valid_bats:
            u = b["name"].upper()
            if u not in fallback_seen:
                fallback_seen.add(u)
                t1_xi.append({"name": b["name"], "role": "BAT", "photoUrl": b.get("photoUrl", "")})
        for row in bat_table_rows:
            nm = row[0].replace("*", "").strip()
            u = nm.upper()
            if is_valid_player_name(nm) and u not in fallback_seen:
                fallback_seen.add(u)
                t1_xi.append({"name": nm, "role": "BAT", "photoUrl": photos.get(u, "")})
        if data["bowler"]["name"] != "BOWLER":
            u = data["bowler"]["name"].upper()
            if u not in fallback_seen:
                fallback_seen.add(u)
                t2_xi.append({"name": data["bowler"]["name"], "role": "BOWL", "photoUrl": data["bowler"].get("photoUrl", "")})
        for row in bowl_table_rows:
            nm = row[0].replace("*", "").strip()
            u = nm.upper()
            if is_valid_player_name(nm) and u not in fallback_seen:
                fallback_seen.add(u)
                t2_xi.append({"name": nm, "role": "BOWL", "photoUrl": photos.get(u, "")})
        t1_key = data["team1"]["abbr"] or "T1"
        t2_key = data["team2"]["abbr"] or "T2"
        if t1_xi or t2_xi:
            data["xi"] = {t1_key: t1_xi[:11], t2_key: t2_xi[:11]}
    else:
        t1_key = data["team1"]["abbr"] or "T1"
        t2_key = data["team2"]["abbr"] or "T2"
        data["xi"] = {t1_key: xi_list[:11], t2_key: xi_list[11:22]}

    for row in bat_table_rows:
        pnm = row[0].replace("*", "").strip().upper()
        if is_valid_player_name(pnm):
            ps = dict(data["playerStats"].get(pnm, {}))
            ps.setdefault("matches", "--")
            ps["runs"] = str(row[3]).split("(")[0].strip() if row[3] else ps.get("runs", "--")
            data["playerStats"][pnm] = ps
    for row in bowl_table_rows:
        pnm = row[0].replace("*", "").strip().upper()
        if is_valid_player_name(pnm):
            ps = dict(data["playerStats"].get(pnm, {}))
            ps["wkts"] = str(row[4]).strip() if len(row) > 4 else ps.get("wkts", "--")
            ps["eco"] = str(row[5]).strip() if len(row) > 5 else ps.get("eco", "--")
            data["playerStats"][pnm] = ps

    data["runGraph"] = {
        "team1": list(RUN_GRAPH_HISTORY["team1_overs"]),
        "team2": list(RUN_GRAPH_HISTORY["team2_overs"]),
    }
    data["source_url"] = CONFIG["crex_url"]
    data["updated_at"] = time.strftime("%H:%M:%S")
    return data


def scraper_loop():
    if not PLAYWRIGHT_OK:
        print("[WARN] Playwright not installed. Run: pip install playwright && playwright install chromium")
        return
    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        page = browser.new_page(viewport={"width": 1280, "height": 900})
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
                    time.sleep(3.0)
                html = page.content()
                LATEST_DATA.update(parse_crex_html(html, url))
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
