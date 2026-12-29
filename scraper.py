"""
CREX Live Cricket Scoreboard + Playing XI & Career Stats Backend (Flask + Playwright + BeautifulSoup)
Optional API enrichment: set environment variable CRICKETDATA_API_KEY (from https://cricketdata.org).
Run: python scraper.py
Open: http://localhost:5000
"""
import os
import re
import threading
import time
from urllib.parse import urljoin
from flask import Flask, jsonify, request, send_from_directory
from flask_cors import CORS
from bs4 import BeautifulSoup

try:
    import requests
    REQUESTS_OK = True
except ImportError:
    REQUESTS_OK = False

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
    "cricketdata_api_key": os.environ.get("CRICKETDATA_API_KEY", "").strip(),
}

RUN_GRAPH_HISTORY = {
    "match_sig": "",
    "team1_overs": [],
    "team2_overs": [],
    "last_t1_ov": -1,
    "last_t1_runs": 0,
    "last_t1_wkts": 0,
    "last_t2_ov": -1,
    "last_t2_runs": 0,
    "last_t2_wkts": 0,
}

# In-memory cache for fetched player profiles (keyed by uppercase player name)
PLAYER_PROFILE_CACHE = {}
BAT_BOUNDARY_CACHE = {}
FULL_XI_CACHE = {"url": "", "xi1": [], "xi2": [], "photos": {}}
CRICBUZZ_XI_CACHE = {
    "url": "", "scorecard_url": "", "points_url": "",
    "xi1": [], "xi2": [], "photos": {},
    "battingRows": [], "bowlingRows": [], "extrasText": "", "totalText": "", "yetToBat": [],
    "pointsRows": [],
    "updated_at": 0, "sc_updated_at": 0, "pts_updated_at": 0,
}  # {NAME_UPPER: {'runs': int, 'balls': int, 'fours': int, 'sixes': int}}

JUNK_WORDS = {
    "M", "C", "C:", "VC", "W", "O", "R", "B", "SR", "ECO", "ER", "BALL", "OVER",
    "LIVE", "CRICKET", "SCORE", "MATCH", "VS", "V", "IN", "AT", "BY", "ON", "TO",
    "4S", "6S", "DOT", "NO", "OUT", "YET", "TO BAT", "BAT", "BOWL", "RR", "CRR", "RRR",
}

LATEST_DATA = {
    "liveLabel": "LIVE",
    "centerStatus": "WAITING",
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
    "innings": 1,
    "target": "",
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


def empty_format_stats():
    return {
        "matches": "N/A",
        "innings": "N/A",
        "runs": "N/A",
        "highScore": "N/A",
        "average": "N/A",
        "strikeRate": "N/A",
        "fifties": "N/A",
        "hundreds": "N/A",
        "wickets": "N/A",
        "bestBowling": "N/A",
        "economy": "N/A",
    }


def abs_url(src, base="https://crex.live"):
    if not src:
        return ""
    src = src.strip()
    if src.startswith("http"):
        return src
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("/"):
        return urljoin(base, src)
    return ""


def abs_img_url(src):
    if not src:
        return ""
    s = src.strip()
    if s.startswith("data:image/svg") or "placeholder" in s.lower() or ("default" in s.lower() and "avatar" in s.lower()):
        return ""
    return abs_url(s)


def clean_team_name(raw):
    if not raw:
        return ""
    txt = re.sub(r"\s+", " ", raw).strip().upper()
    txt = re.sub(r"[^A-Z0-9\s\-&]", "", txt).strip()
    if not txt or len(txt) < 2 or txt in JUNK_WORDS:
        return ""
    bad_tokens = ("HIGHLIGHT", "NEWS", "VIDEO", "PREVIEW", "RECAP", "COMMENTARY", "SCORECARD", "SUMMARY", "FANTASY", "DREAM11", "PREDICTION", "UPDATE", "SCHEDULE", "REPORT")
    if any(bt in txt for bt in bad_tokens):
        return ""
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
    s = text or ""
    # Format A: "(20.0) 198-8" (CREX right-side team header)
    m_rev = re.search(r"\(\s*(\d{1,3}(?:\.[0-5])?)\s*\)\s*(\d{1,3})\s*[-/]\s*(\d{1,2})", s)
    if m_rev:
        return int(m_rev.group(2)), int(m_rev.group(3)), m_rev.group(1)
    # Format B: "195-6 (20.0)"
    m = re.search(r"(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(?(\d{1,3}(?:\.[0-5])?)?\)?", s)
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), (m.group(3) or "0.0")


def parse_bowl_figure(text):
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


def normalize_role(role_txt):
    r = (role_txt or "").upper()
    if "WK" in r or "KEEP" in r:
        return "Wicketkeeper"
    if "ALL" in r or re.search(r"\bAR\b", r):
        return "All-Rounder"
    if "BOWL" in r:
        return "Bowler"
    return "Batter"


def is_valid_player_name(nm):
    if not nm:
        return False
    u = nm.strip().upper()
    if len(u) < 3 or len(u) > 35:
        return False
    if u in JUNK_WORDS or re.fullmatch(r"[\d\s\-/.()*]+", u):
        return False
    if any(k in u for k in ("BATTER", "BOWLER", "EXTRAS", "TOTAL", "YET TO BAT", "FALL OF", "UMPIRE", "REFEREE")):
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
        data["xi"] = {}
        data["playerPhotos"] = {}
        data["playerStats"] = {}

    # 1. Team Names from title / og:title / headings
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
        data["team1"]["short"] = t1_name_found[:12]
        data["team1"]["abbr"] = make_abbr(t1_name_found)
    if t2_name_found:
        data["team2"]["name"] = t2_name_found
        data["team2"]["short"] = t2_name_found[:12]
        data["team2"]["abbr"] = make_abbr(t2_name_found)

    # 2. Unique Team Scores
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

    # Detect 1st innings early (toss text present & no chase/result text) so bowler figures never leak into team2 box
    is_chase_or_done = bool(re.search(r"\b(need\s+\d+\s+runs?|target[:\s]+\d+|won\s+by|lead\s+by|trail\s+by)\b", text_all, re.I))
    has_toss_only = bool(re.search(r"\b(opt\s+to\s+(?:bat|bowl)|chose\s+to\s+(?:bat|bowl)|elected\s+to\s+(?:bat|bowl))\b", text_all, re.I)) and not is_chase_or_done

    if len(found_scores) < 2 and not has_toss_only:
        for pat, rev in (
            (r"\b(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(\s*(\d{1,3}(?:\.[0-5])?)\s*\)", False),
            (r"\(\s*(\d{1,3}(?:\.[0-5])?)\s*\)\s*(\d{1,3})\s*[-/]\s*(\d{1,2})\b", True),
        ):
            for m in re.finditer(pat, text_all[:2200]):
                if rev:
                    parsed = (int(m.group(2)), int(m.group(3)), m.group(1))
                else:
                    parsed = (int(m.group(1)), int(m.group(2)), m.group(3))
                # Skip invalid wickets or tiny bowler figures like 0-2 (1.0) during 2nd innings fallback
                if parsed[1] > 10:
                    continue
                if found_scores and (
                    (parsed[0] <= 10 and parsed[2] == found_scores[0][2])
                    or (is_chase_or_done and parsed[0] < 25)
                ):
                    continue
                sig = f"{parsed[0]}-{parsed[1]}-{parsed[2]}"
                if sig not in seen_sig:
                    seen_sig.add(sig)
                    found_scores.append(parsed)
                if len(found_scores) >= 2:
                    break
            if len(found_scores) >= 2:
                break

    if len(found_scores) >= 1:
        r, w, ov = found_scores[0]
        data["team1"]["runs"], data["team1"]["wickets"], data["team1"]["oversText"] = r, w, ov
        data["team1"]["balls"] = overs_to_balls(ov)
        update_run_graph("team1", r, ov, w)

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
    is_valid_t2_score = (
        len(found_scores) >= 2
        and f"{found_scores[1][0]}-{found_scores[1][1]}-{found_scores[1][2]}" != t1_sig
        and not (target_val and int(target_val) >= 50 and found_scores[1][0] < 25)
    )
    if is_valid_t2_score:
        data["innings"] = 2
        r, w, ov = found_scores[1]
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"] = r, w, ov
        data["team2"]["balls"] = overs_to_balls(ov)
        data["team2"]["displayScore"] = f"{r}-{w}"
        data["team2"]["displayOv"] = f"({ov})"
        update_run_graph("team2", r, ov, w)
    elif target_val:
        data["innings"] = 2
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"], data["team2"]["balls"] = max(int(target_val) - 1, 0), 0, "", 0
        data["team2"]["displayScore"] = f"TARGET {target_val}"
        data["team2"]["displayOv"] = ""
    else:
        data["innings"] = 1
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"], data["team2"]["balls"] = 0, 0, "0.0", 0
        data["team2"]["displayScore"] = "YET TO BAT"
        data["team2"]["displayOv"] = ""

    # 3. Team Flag / Logo URLs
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

    # 4. Match Status (strip pill only — center box strictly live ball-by-ball!)
    status_candidates = []
    for el in soup.select(".result-box, .final-result, .match-status, .toss-text, .need-text, .match-info"):
        st = re.sub(r"\s+", " ", el.get_text(" ", strip=True))
        if st and st.upper() not in JUNK_WORDS and len(st) >= 4:
            status_candidates.append(st)
    preferred = [s for s in status_candidates if re.search(r"need|lead|won|opt|trail|stump|drink|inning|lunch|tea|delay|rain", s, re.I)]
    best_status = preferred[0] if preferred else (status_candidates[0] if status_candidates else "")
    data["stripStatus"] = best_status[:64].upper() if best_status else f"{data['team1']['abbr']} VS {data['team2']['abbr']} LIVE"
    data["centerStatus"] = "LIVE"

    # 5. CRR / RRR / P'SHIP / Next Bat / Last Wkt
    crr_m = re.search(r"CRR[:\s]+([\d.]+)", text_all, re.I)
    if crr_m:
        data["crr"] = crr_m.group(1)
    rrr_m = re.search(r"RRR[:\s]+([\d.]+|--)", text_all, re.I)
    if rrr_m:
        data["rrr"] = rrr_m.group(1)
    ps_m = re.search(r"P['’]?\s*SHIP[:\s]+([\d]+\s*\(\d+\))", text_all, re.I)
    if ps_m:
        data["pship"] = ps_m.group(1).replace(" ", "")
    lw_found = ""
    lw_el = soup.select_one(".last-wicket, .fall-of-wicket, [class*='last-wkt'], [class*='last-wicket']")
    if lw_el:
        lw_txt = re.sub(r"Last\s*(?:Wkt|Wicket)[:\s\-]*", "", lw_el.get_text(" ", strip=True), flags=re.I).strip().upper()
        if lw_txt and lw_txt not in JUNK_WORDS:
            lw_found = lw_txt[:36]
    if not lw_found:
        m_lw = re.search(r"Last\s*(?:Wkt|Wicket)\s*[:\-]\s*([A-Za-z][A-Za-z .'-]{2,28}(?:\s+\d+\s*\(\d+\))?)", text_all, re.I)
        if m_lw:
            cand_lw = m_lw.group(1).strip().upper()
            if cand_lw and cand_lw not in JUNK_WORDS:
                lw_found = cand_lw[:36]
    if lw_found:
        data["lastWkt"] = lw_found

    nb_found = ""
    nb_el = soup.select_one(".next-batsman, .yet-to-bat-name, [class*='next-bat'], [class*='yet-to-bat']")
    if nb_el:
        nb_txt = re.sub(r"Next\s*(?:Bat|Batsman|Batter)[:\s\-]*", "", nb_el.get_text(" ", strip=True), flags=re.I).strip().upper()
        if nb_txt and nb_txt not in JUNK_WORDS:
            nb_found = nb_txt.split(",")[0].strip()[:30]
    if not nb_found:
        m_nb = re.search(r"Next\s*(?:Bat|Batsman|Batter)\s*[:\-]\s*([A-Za-z][A-Za-z .'-]{2,28})", text_all, re.I)
        if m_nb:
            cand_nb = m_nb.group(1).strip().upper()
            if cand_nb and cand_nb not in JUNK_WORDS:
                nb_found = cand_nb[:30]
    if nb_found:
        data["nextBat"] = nb_found

    # 6. Harvest ALL player photos (cards + img[alt] + lazy srcset + CREX player CDN)
    def get_img_url(img_el):
        if not img_el:
            return ""
        for attr in ("src", "data-src", "ng-src", "data-lazy-src", "data-original"):
            val = (img_el.get(attr) or "").strip()
            if val and not val.startswith("data:"):
                u = abs_img_url(val)
                if u:
                    return u
        srcset = (img_el.get("srcset") or "").strip()
        if srcset:
            first = srcset.split(",")[0].strip().split()[0]
            if first and not first.startswith("data:"):
                u = abs_img_url(first)
                if u:
                    return u
        return ""

    def is_player_photo_url(u):
        if not u:
            return False
        lu = u.lower()
        if any(bad in lu for bad in ("flag", "team", "logo", "banner", "ads", "icon", "placeholder", "default", "blank")):
            return False
        return True

    photos = dict(data.get("playerPhotos", {}))
    # 6a. Card-based harvesting
    for card in soup.select(".batsmen-info-wrapper, .bowler-info-wrapper, .live-batsman-row, .live-bowler-row, .playingxi-card, .player-card, .squad-player, .batsmen-partnership > div, [class*='player-row'], [class*='batsmen'], [class*='bowler']"):
        nm_el = card.select_one(".batsmen-name, .bowler-name, .player-name, .p-name, .name, a")
        img_el = card.select_one("img")
        if nm_el and img_el:
            nm = nm_el.get_text(" ", strip=True).replace("*", "").strip().upper()
            url_img = get_img_url(img_el)
            if is_valid_player_name(nm) and is_player_photo_url(url_img):
                photos[nm] = url_img
    # 6b. Global img[alt] harvesting (catches CREX avatars in any layout/wrapper)
    for img_el in soup.select("img[alt]"):
        alt_nm = (img_el.get("alt") or "").replace("*", "").strip().upper()
        url_img = get_img_url(img_el)
        if is_valid_player_name(alt_nm) and is_player_photo_url(url_img):
            photos.setdefault(alt_nm, url_img)
    # 6c. Positional fallback for CREX's 3-avatar live strip (cricketvectors/players images)
    live_player_imgs = [
        get_img_url(im) for im in soup.select(".batsmen-partnership img, .live-player-img img, img[src*='player' i], img[src*='cricketvectors' i]")
        if is_player_photo_url(get_img_url(im))
    ]
    data["playerPhotos"] = photos

    def lookup_photo(name_u):
        if name_u in photos:
            return photos[name_u]
        parts = name_u.split()
        last = parts[-1] if parts else name_u
        for k, v in photos.items():
            if name_u in k or k in name_u or (len(last) >= 4 and last in k):
                return v
        return ""

    # 7. Live 2 Batsmen
    bat_rows = soup.select(".batsmen-partnership .batsmen-info-wrapper, .live-batsman-row, .batsmen-info-wrapper")
    valid_bats = []
    for row in bat_rows:
        name_el = row.select_one(".batsmen-name, .player-name, .p-name, .name")
        if not name_el:
            continue
        raw_nm = name_el.get_text(" ", strip=True)
        nm_clean = raw_nm.replace("*", "").strip().upper()
        if not is_valid_player_name(nm_clean) or any(b["name"] == nm_clean for b in valid_bats):
            continue
        stat_el = row.select_one(".batsmen-score, .player-score, .score")
        img_el = row.select_one("img")
        row_txt = row.get_text(" ", strip=True)
        r, b, sr, fours, sixes = 0, 0, "0.00", 0, 0
        m = re.search(r"(\d{1,3})\s*\((\d{1,3})\)", (stat_el.get_text(" ", strip=True) if stat_el else row_txt))
        if m:
            r, b = int(m.group(1)), int(m.group(2))
            sr = f"{(r / b * 100):.2f}" if b > 0 else "0.00"
        f4_el = row.select_one(".fours, [class*='four']")
        f6_el = row.select_one(".sixes, [class*='six']")
        m4 = re.search(r"(?:4'?s?\s*[:\-\s]\s*(\d+)|(\d+)\s*x\s*4\b)", row_txt, re.I)
        m6 = re.search(r"(?:6'?s?\s*[:\-\s]\s*(\d+)|(\d+)\s*x\s*6\b)", row_txt, re.I)
        if f4_el and re.search(r"\d+", f4_el.get_text(strip=True)):
            fours = int(re.search(r"\d+", f4_el.get_text(strip=True)).group(0))
        elif m4:
            fours = int(m4.group(1) or m4.group(2))
        if f6_el and re.search(r"\d+", f6_el.get_text(strip=True)):
            sixes = int(re.search(r"\d+", f6_el.get_text(strip=True)).group(0))
        elif m6:
            sixes = int(m6.group(1) or m6.group(2))
        purl = (get_img_url(img_el) if is_player_photo_url(get_img_url(img_el)) else "") or lookup_photo(nm_clean)
        row_classes = " ".join(row.get("class") or []).lower()
        has_bat_icon = bool(row.select_one("img[src*='bat' i], img[alt*='bat' i], .strike-icon, [class*='strike']"))
        is_striker_row = (
            ("*" in raw_nm)
            or ("*" in row_txt)
            or ("on-strike" in row_classes)
            or ("striker" in row_classes)
            or has_bat_icon
        )
        valid_bats.append({
            "name": nm_clean, "runs": r, "balls": b, "fours": fours, "sixes": sixes,
            "sr": sr, "striker": is_striker_row, "photoUrl": purl,
        })
        if len(valid_bats) >= 2:
            break
    if len(valid_bats) >= 1:
        data["bat1"] = valid_bats[0]
    if len(valid_bats) >= 2:
        data["bat2"] = valid_bats[1]
        if data["bat1"]["striker"] and data["bat2"]["striker"]:
            # Keep only the one with literal '*' in raw text if both had icon/class
            data["bat2"]["striker"] = False

    # 8. Live Bowler (checks dedicated bowler blocks + CREX 3rd card inside .batsmen-partnership + text fallback)
    bat_names = {data["bat1"]["name"], data["bat2"]["name"]}
    team_abbrs = {
        (data.get("team1", {}).get("abbr") or "").upper(),
        (data.get("team2", {}).get("abbr") or "").upper(),
        (data.get("team1", {}).get("name") or "").upper(),
        (data.get("team2", {}).get("name") or "").upper(),
    }
    bowl_candidates = soup.select(
        ".bowler-info-wrapper, .live-bowler-row, .bowler-row, .bowler-card, .bowler-stats, "
        "[class*='bowler'], .batsmen-partnership .batsmen-info-wrapper, .batsmen-info-wrapper"
    )
    best_bowler, fallback_bowler = None, None
    for b_el in bowl_candidates:
        el_txt = b_el.get_text(" ", strip=True)
        fig = parse_bowl_figure(el_txt)
        nm_el = b_el.select_one(".bowler-name, .batsmen-name, .player-name, .p-name, .name, a")
        raw_nm = nm_el.get_text(" ", strip=True) if nm_el else ""
        nm = raw_nm.replace("*", "").strip().upper()
        if not nm or not is_valid_player_name(nm):
            # Fallback: extract player name appearing right before the W-R (OV) figure
            m_nm = re.search(r"([A-Za-z][A-Za-z .'-]{2,26})\s+\d{1,2}\s*-\s*\d{1,3}\s*\(\d{1,3}(?:\.[0-5])?\)", el_txt)
            if m_nm:
                nm = m_nm.group(1).strip().upper()
                raw_nm = nm
        if not is_valid_player_name(nm) or nm in bat_names or nm in team_abbrs:
            continue
        img_el = b_el.select_one("img")
        raw_img = get_img_url(img_el)
        if raw_img and ("flag" in raw_img.lower() or "team" in raw_img.lower()):
            raw_img = ""
        purl = raw_img or lookup_photo(nm)
        if fig:
            w, r, ov = fig
            b = overs_to_balls(ov)
            cand = {
                "name": nm, "wickets": w, "runs": r, "balls": b, "oversText": ov,
                "eco": f"{(r / (b / 6)):.2f}" if b > 0 else "0.00", "photoUrl": purl,
            }
            if "*" in raw_nm or b > 0:
                best_bowler = cand
                break
            if not best_bowler:
                best_bowler = cand
        elif "bowler" in " ".join(b_el.get("class") or []).lower() and not fallback_bowler:
            fallback_bowler = {
                "name": nm, "wickets": 0, "runs": 0, "balls": 0, "oversText": "0.0",
                "eco": "0.00", "photoUrl": purl,
            }
    if best_bowler:
        data["bowler"] = best_bowler
    elif fallback_bowler:
        data["bowler"] = fallback_bowler
    else:
        # Final regex scan on page text for live bowler figure e.g. "M Starc 1-24 (3.2)"
        for m in re.finditer(r"([A-Za-z][A-Za-z .'-]{2,26})\s+(\d{1,2})\s*-\s*(\d{1,3})\s*\((\d{1,3}(?:\.[0-5])?)\)", text_all):
            nm = m.group(1).strip().upper()
            if not is_valid_player_name(nm) or nm in bat_names or nm in team_abbrs:
                continue
            w, r, ov = int(m.group(2)), int(m.group(3)), m.group(4)
            b = overs_to_balls(ov)
            if w <= 10 and r <= 180 and b >= 0:
                data["bowler"] = {
                    "name": nm, "wickets": w, "runs": r, "balls": b, "oversText": ov,
                    "eco": f"{(r / (b / 6)):.2f}" if b > 0 else "0.00",
                    "photoUrl": lookup_photo(nm),
                }
                break

    # 8b. Ensure bat1, bat2 & bowler photos always fill immediately from lookup_photo / live strip
    for idx_slot, slot in enumerate(("bat1", "bat2", "bowler")):
        if not data[slot].get("photoUrl"):
            nm_s = (data[slot].get("name") or "").upper()
            found_p = lookup_photo(nm_s) if is_valid_player_name(nm_s) else ""
            if not found_p and idx_slot < len(live_player_imgs):
                cand_u = live_player_imgs[idx_slot]
                # Never assign the exact same image URL to two different players
                used_urls = {data[k].get("photoUrl") for k in ("bat1", "bat2", "bowler") if k != slot and data[k].get("photoUrl")}
                if cand_u not in used_urls:
                    found_p = cand_u
            if found_p:
                data[slot]["photoUrl"] = found_p

    # 9. Current Over Balls & Auto Event FX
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

    # 10. Exact OVER number from oversText & live ball-by-ball centerStatus
    ov_txt = str(data["team1"].get("oversText") or "0.0")
    try:
        parts = ov_txt.split(".")
        comp_ov = int(parts[0])
        cur_ball = int(parts[1]) if len(parts) > 1 else 0
        cur_over_num = comp_ov if (cur_ball == 0 and comp_ov > 0) else (comp_ov + 1)
    except Exception:
        cur_over_num = 1
    data["overLabel"] = f"OVER {cur_over_num}:"

    if data.get("overBalls"):
        total_ov_runs = 0
        for b in data["overBalls"]:
            m = re.match(r"^(\d+)", str(b))
            if m:
                total_ov_runs += int(m.group(1))
        data["overRunsText"] = f"= {total_ov_runs} RUNS"
        lb = str(data["overBalls"][-1]).strip().upper()
        if lb == "0":
            data["centerStatus"] = "DOT BALL"
        elif lb == "1":
            data["centerStatus"] = "1 RUN"
        elif lb in ("2", "3", "5"):
            data["centerStatus"] = f"{lb} RUNS"
        elif lb == "4":
            data["centerStatus"] = "FOUR"
        elif lb == "6":
            data["centerStatus"] = "SIX"
        elif "W" in lb and "WD" not in lb:
            data["centerStatus"] = "OUT!"
        elif "WD" in lb:
            data["centerStatus"] = "WIDE"
        elif "NB" in lb:
            data["centerStatus"] = "NO BALL"
        else:
            data["centerStatus"] = lb

    # 11. Live Scorecard tables (with exact 4s & 6s extraction for bat1/bat2)
    bat_table_rows, bowl_table_rows = [], []
    bat_fours_sixes = {}
    for tbl in soup.select("table"):
        ths = [th.get_text(" ", strip=True).upper() for th in tbl.select("thead th, tr:first-child th")]
        idx_4 = next((i for i, h in enumerate(ths) if h in ("4S", "4'S", "FOURS")), -1)
        idx_6 = next((i for i, h in enumerate(ths) if h in ("6S", "6'S", "SIXES")), -1)
        idx_r = next((i for i, h in enumerate(ths) if h in ("R", "RUNS")), -1)
        idx_b = next((i for i, h in enumerate(ths) if h in ("B", "BALLS")), -1)
        idx_sr = next((i for i, h in enumerate(ths) if h in ("SR", "S/R", "STRIKE RATE")), -1)
        for tr in tbl.select("tr"):
            tds = [td.get_text(" ", strip=True) for td in tr.select("td")]
            if not tds:
                continue
            t0u = (tds[0] or "").upper()
            if "EXTRAS" in t0u and len(tds) >= 2 and not data.get("extrasText"):
                data["extrasText"] = " ".join(x for x in tds[1:] if x).strip()
                continue
            if t0u.startswith("TOTAL") and len(tds) >= 2 and not data.get("totalText"):
                data["totalText"] = " ".join(x for x in tds[1:] if x).strip()
                continue
            if len(tds) >= 5 and re.match(r"^[\d.]+$", tds[1] or ""):
                bowl_table_rows.append([tds[0], tds[1], tds[2], tds[3], tds[4], tds[5] if len(tds) > 5 else "--"])
            elif len(tds) >= 3 and "BATTER" not in t0u and "TOTAL" not in t0u and "EXTRAS" not in t0u:
                is_not_out = "not out" in (tds[1] or "").lower() or "batting" in (tds[1] or "").lower() or "*" in tds[0]
                disp_r = tds[idx_r] if 0 <= idx_r < len(tds) else tds[2]
                if not re.search(r"\d+", disp_r or ""):
                    continue
                disp_b = tds[idx_b] if 0 <= idx_b < len(tds) else ""
                f4, s6 = None, None
                if 0 <= idx_4 < len(tds) and re.fullmatch(r"\d+", tds[idx_4]):
                    f4 = int(tds[idx_4])
                if 0 <= idx_6 < len(tds) and re.fullmatch(r"\d+", tds[idx_6]):
                    s6 = int(tds[idx_6])
                if (f4 is None or s6 is None) and len(tds) >= 6:
                    # Fallback for standard CREX [Batter, Status, R, B, 4s, 6s, SR] or [Batter, R, B, 4s, 6s, SR]
                    if re.fullmatch(r"\d+", tds[-2]) and re.fullmatch(r"\d+", tds[-3]):
                        f4, s6 = int(tds[-3]), int(tds[-2])
                if not disp_b:
                    m_rb = re.search(r"\((\d+)\)", disp_r or "")
                    if m_rb:
                        disp_b = m_rb.group(1)
                sr_txt = tds[idx_sr] if (0 <= idx_sr < len(tds) and re.search(r"\d", tds[idx_sr] or "")) else ""
                if not sr_txt:
                    rm = re.search(r"\d+", disp_r or "")
                    bm = re.search(r"\d+", disp_b or "")
                    if rm and bm and int(bm.group(0)) > 0:
                        sr_txt = f"{(int(rm.group(0)) / int(bm.group(0)) * 100):.2f}"
                bat_table_rows.append([
                    tds[0],
                    "NOT OUT" if is_not_out else (tds[1] or ""),
                    "",
                    disp_r,
                    is_not_out,
                    disp_b if disp_b else "--",
                    str(f4) if f4 is not None else "--",
                    str(s6) if s6 is not None else "--",
                    sr_txt if sr_txt else "--",
                ])
                if f4 is not None and s6 is not None:
                    bnm = re.sub(r"\(.*?\)", "", tds[0]).replace("*", "").strip().upper()
                    if is_valid_player_name(bnm):
                        bat_fours_sixes[bnm] = (f4, s6)

    # Sync 4s/6s from scorecard table + live ball-by-ball run/ball delta tracker
    for slot in ("bat1", "bat2"):
        bp = data.get(slot)
        if not bp or not bp.get("name"):
            continue
        bkey = bp["name"].upper()
        matched_fs = bat_fours_sixes.get(bkey)
        if not matched_fs:
            last_w = bkey.split()[-1] if bkey.split() else ""
            for k, v in bat_fours_sixes.items():
                if bkey in k or k in bkey or (len(last_w) >= 4 and last_w in k):
                    matched_fs = v
                    break
        prev = BAT_BOUNDARY_CACHE.get(bkey)
        cur_r, cur_b = int(bp.get("runs") or 0), int(bp.get("balls") or 0)
        if matched_fs:
            bp["fours"], bp["sixes"] = matched_fs[0], matched_fs[1]
        elif prev:
            dr = cur_r - prev["runs"]
            db = cur_b - prev["balls"]
            bp["fours"] = max(int(bp.get("fours") or 0), prev["fours"])
            bp["sixes"] = max(int(bp.get("sixes") or 0), prev["sixes"])
            if db == 1 and dr == 4:
                bp["fours"] += 1
            elif db == 1 and dr == 6:
                bp["sixes"] += 1
        BAT_BOUNDARY_CACHE[bkey] = {"runs": cur_r, "balls": cur_b, "fours": int(bp.get("fours") or 0), "sixes": int(bp.get("sixes") or 0)}
    if bat_table_rows:
        data["battingRows"] = bat_table_rows[:11]
        if not data["bat1"].get("striker") and not data["bat2"].get("striker"):
            for rw in bat_table_rows:
                rw_nm = str(rw[0] or "")
                rw_sc = str(rw[3] or "")
                if "*" in rw_nm or "*" in rw_sc:
                    clean_rw = rw_nm.replace("*", "").strip().upper()
                    if clean_rw and (clean_rw in data["bat1"]["name"] or data["bat1"]["name"] in clean_rw):
                        data["bat1"]["striker"] = True
                        break
                    if clean_rw and (clean_rw in data["bat2"]["name"] or data["bat2"]["name"] in clean_rw):
                        data["bat2"]["striker"] = True
                        break
        if (not data.get("lastWkt") or data.get("lastWkt") == "--"):
            dismissed_rows = [rw for rw in bat_table_rows if not rw[4]]
            if dismissed_rows:
                last_out = dismissed_rows[-1]
                data["lastWkt"] = f"{str(last_out[0]).replace('*', '').strip().upper()} {last_out[3]}"[:36]
    if bowl_table_rows:
        data["bowlingRows"] = bowl_table_rows[:8]
        if data["bowler"]["balls"] == 0 or data["bowler"]["name"] == "BOWLER":
            pick = next((rw for rw in bowl_table_rows if "*" in rw[0]), bowl_table_rows[-1])
            pnm = pick[0].replace("*", "").strip().upper()
            if is_valid_player_name(pnm):
                ov_s = str(pick[1]).strip()
                r_s = int(re.sub(r"\D", "", str(pick[3])) or 0)
                w_s = int(re.sub(r"\D", "", str(pick[4])) or 0)
                b_s = overs_to_balls(ov_s)
                eco_s = str(pick[5]).strip() if len(pick) > 5 and pick[5] != "--" else (f"{(r_s / (b_s / 6)):.2f}" if b_s > 0 else "0.00")
                data["bowler"] = {
                    "name": pnm, "wickets": w_s, "runs": r_s, "balls": b_s, "oversText": ov_s,
                    "eco": eco_s, "photoUrl": lookup_photo(pnm),
                }

    # 12. Playing XI extraction with Role, Jersey, Captain (C), Vice-Captain (VC), Photo & Profile URL
    xi_list = []
    for card in soup.select(".playingxi-card, .squad-player, .player-card, [class*='playing-xi'] [class*='player'], .playing-xi-wrapper a, .xi-player"):
        nm_el = card.select_one(".player-name, .p-name, .name") or card
        raw_nm = nm_el.get_text(" ", strip=True)
        full_card_txt = card.get_text(" ", strip=True)
        is_c = bool(re.search(r"\(\s*C\s*\)|\bCAPT(?:AIN)?\b", full_card_txt, re.I) or card.select_one(".captain-badge, .c-badge"))
        is_vc = bool(re.search(r"\(\s*VC\s*\)", full_card_txt, re.I) or card.select_one(".vc-badge"))
        role_el = card.select_one(".player-role, .role, .p-role")
        role_hint = role_el.get_text(" ", strip=True) if role_el else full_card_txt
        role = normalize_role(role_hint)
        # Strip role suffixes, captain/wk tags, and overseas plane emoji BEFORE validating player name
        clean_nm = raw_nm
        clean_nm = re.sub(r"[\u2708\ufe0f✈]+", " ", clean_nm)
        clean_nm = re.sub(r"\(\s*(?:C|VC|WK|IMP|SUB)\s*\)", " ", clean_nm, flags=re.I)
        clean_nm = re.sub(
            r"\b(?:batting\s+|bowling\s+)?(?:all[-\s]?rounder|wk[-\s]?batter|wicket[-\s]?keeper|bat(?:ter|sman)|bowler|captain|vice[-\s]?captain|spin|pace|fast|medium)\b",
            " ", clean_nm, flags=re.I
        )
        clean_nm = re.sub(r"\s+", " ", clean_nm.replace("*", "")).strip(" -|•,")
        if not is_valid_player_name(clean_nm) or any(x["name"].upper() == clean_nm.upper() for x in xi_list):
            continue
        j_el = card.select_one(".jersey, .j-no, .shirt-no")
        jersey = re.sub(r"\D", "", j_el.get_text(strip=True)) if j_el else ""
        img_el = card.select_one("img")
        purl = abs_img_url((img_el.get("src") or img_el.get("data-src") or img_el.get("ng-src")) if img_el else "") or lookup_photo(clean_nm.upper())
        link_el = card if card.name == "a" else card.select_one("a[href]")
        profile_url = abs_url(link_el.get("href")) if (link_el and link_el.get("href")) else ""

        card_txt = card.get_text(" ", strip=True)
        m_mat = re.search(r"\bM(?:at(?:ches)?)?[:\s]+(\d+)", card_txt, re.I)
        m_run = re.search(r"\bR(?:uns)?[:\s]+(\d+)", card_txt, re.I)
        m_avg = re.search(r"\bAv(?:g|erage)?[:\s]+([\d.]+)", card_txt, re.I)
        m_sr = re.search(r"\bSR[:\s]+([\d.]+)", card_txt, re.I)
        m_wkt = re.search(r"\bW(?:kts?|ickets?)?[:\s]+(\d+)", card_txt, re.I)
        m_eco = re.search(r"\bEc(?:on|o)?[:\s]+([\d.]+)", card_txt, re.I)
        p_stats = {
            "matches": m_mat.group(1) if m_mat else "N/A",
            "runs": m_run.group(1) if m_run else "N/A",
            "avg": m_avg.group(1) if m_avg else "N/A",
            "sr": m_sr.group(1) if m_sr else "N/A",
            "wkts": m_wkt.group(1) if m_wkt else "N/A",
            "eco": m_eco.group(1) if m_eco else "N/A",
        }
        if any(v != "N/A" for v in p_stats.values()):
            data["playerStats"][clean_nm.upper()] = p_stats
        xi_list.append({
            "name": clean_nm,
            "role": role,
            "jersey": jersey or "—",
            "isCaptain": is_c,
            "isViceCaptain": is_vc,
            "photoUrl": purl,
            "profileUrl": profile_url,
            "stats": p_stats,
        })
        if len(xi_list) >= 22:
            break

    t1_key = data["team1"]["abbr"] or "T1"
    t2_key = data["team2"]["abbr"] or "T2"
    # Detect separate team squad containers if CREX renders both teams side-by-side
    team_containers = soup.select(".playing-xi-team, .squad-team, .team-squad, [class*='playingxi-team'], [class*='team-xi']")
    if len(team_containers) >= 2:
        def parse_container(c_el):
            out = []
            for cd in c_el.select(".playingxi-card, .squad-player, .player-card, .xi-player, a[href*='player']"):
                nm_el = cd.select_one(".player-name, .p-name, .name") or cd
                r_nm = nm_el.get_text(" ", strip=True)
                f_txt = cd.get_text(" ", strip=True)
                is_c = bool(re.search(r"\(\s*C\s*\)|\bCAPT(?:AIN)?\b", f_txt, re.I) or cd.select_one(".captain-badge, .c-badge"))
                is_vc = bool(re.search(r"\(\s*VC\s*\)", f_txt, re.I) or cd.select_one(".vc-badge"))
                r_el = cd.select_one(".player-role, .role, .p-role")
                role = normalize_role(r_el.get_text(" ", strip=True) if r_el else f_txt)
                cn = re.sub(r"[\u2708\ufe0f✈]+", " ", r_nm)
                cn = re.sub(r"\(\s*(?:C|VC|WK|IMP|SUB)\s*\)", " ", cn, flags=re.I)
                cn = re.sub(r"\b(?:batting\s+|bowling\s+)?(?:all[-\s]?rounder|wk[-\s]?batter|wicket[-\s]?keeper|bat(?:ter|sman)|bowler|captain|vice[-\s]?captain|spin|pace|fast|medium)\b", " ", cn, flags=re.I)
                cn = re.sub(r"\s+", " ", cn.replace("*", "")).strip(" -|•,")
                if not is_valid_player_name(cn) or any(x["name"].upper() == cn.upper() for x in out):
                    continue
                im = cd.select_one("img")
                pu = abs_img_url((im.get("src") or im.get("data-src") or im.get("ng-src")) if im else "") or lookup_photo(cn.upper())
                ln = cd if cd.name == "a" else cd.select_one("a[href]")
                out.append({
                    "name": cn, "role": role, "jersey": "—", "isCaptain": is_c, "isViceCaptain": is_vc,
                    "photoUrl": pu, "profileUrl": abs_url(ln.get("href")) if (ln and ln.get("href")) else "", "stats": {},
                })
                if len(out) >= 11:
                    break
            return out
        c1 = parse_container(team_containers[0])
        c2 = parse_container(team_containers[1])
        if c1 and c2:
            data["xi"] = {t1_key: c1, t2_key: c2}
        elif xi_list:
            data["xi"] = {t1_key: list(xi_list), t2_key: []}
    elif xi_list:
        # Start Team 1 with the full CREX squad tab (played + playing + upcoming)
        data["xi"] = {t1_key: list(xi_list), t2_key: []}

    # Always merge already-played, currently-playing, and upcoming players with photos into both teams
    xi_cur = dict(data.get("xi") or {})
    t1_list = list(xi_cur.get(t1_key) or [])
    t2_list = list(xi_cur.get(t2_key) or [])
    seen_t1 = {p["name"].upper() for p in t1_list if p.get("name")}
    seen_t2 = {p["name"].upper() for p in t2_list if p.get("name")}

    def add_if_new(target_list, seen_set, raw_name, role_label, direct_photo=""):
        nm_clean = re.sub(r"[✈️✈]+", " ", str(raw_name or ""))
        nm_clean = re.sub(r"\(\s*(?:C|VC|WK|IMP|SUB)\s*\)", " ", nm_clean, flags=re.I)
        nm_clean = re.sub(r"\s+", " ", nm_clean.replace("*", "")).strip(" -|•,")
        u = nm_clean.upper()
        if not is_valid_player_name(nm_clean) or u in seen_set:
            return
        seen_set.add(u)
        target_list.append({
            "name": nm_clean,
            "role": role_label,
            "jersey": "—",
            "isCaptain": False,
            "isViceCaptain": False,
            "photoUrl": direct_photo or lookup_photo(u),
            "profileUrl": "",
            "stats": {},
        })

    # Team 1: currently batting (bat1, bat2) + already batted (battingRows)
    for b in valid_bats:
        add_if_new(t1_list, seen_t1, b.get("name"), "Batter", b.get("photoUrl", ""))
    for rw in bat_table_rows:
        add_if_new(t1_list, seen_t1, rw[0], "Batter")

    # Team 2: currently bowling (bowler) + already bowled (bowlingRows)
    if data.get("bowler", {}).get("name") and data["bowler"]["name"] != "BOWLER":
        add_if_new(t2_list, seen_t2, data["bowler"]["name"], "Bowler", data["bowler"].get("photoUrl", ""))
    for rw in bowl_table_rows:
        add_if_new(t2_list, seen_t2, rw[0], "Bowler")

    # Backfill missing photoUrl on every player from harvested playerPhotos
    for pl in t1_list + t2_list:
        if not pl.get("photoUrl"):
            pl["photoUrl"] = lookup_photo(pl["name"].upper())

    if t1_list or t2_list:
        data["xi"] = {t1_key: t1_list, t2_key: t2_list}
    elif bat_table_rows or bowl_table_rows or valid_bats:
        seen_fb = set()
        t1_xi, t2_xi = [], []
        for b in valid_bats:
            u = b["name"].upper()
            if u not in seen_fb:
                seen_fb.add(u)
                t1_xi.append({"name": b["name"], "role": "Batter", "jersey": "—", "isCaptain": False, "isViceCaptain": False, "photoUrl": b.get("photoUrl", ""), "profileUrl": "", "stats": {}})
        for row in bat_table_rows:
            nm = row[0].replace("*", "").strip()
            u = nm.upper()
            if is_valid_player_name(nm) and u not in seen_fb:
                seen_fb.add(u)
                t1_xi.append({"name": nm, "role": "Batter", "jersey": "—", "isCaptain": False, "isViceCaptain": False, "photoUrl": lookup_photo(u), "profileUrl": "", "stats": {}})
        if data["bowler"]["name"] != "BOWLER":
            u = data["bowler"]["name"].upper()
            if u not in seen_fb:
                seen_fb.add(u)
                t2_xi.append({"name": data["bowler"]["name"], "role": "Bowler", "jersey": "—", "isCaptain": False, "isViceCaptain": False, "photoUrl": data["bowler"].get("photoUrl", ""), "profileUrl": "", "stats": {}})
        for row in bowl_table_rows:
            nm = row[0].replace("*", "").strip()
            u = nm.upper()
            if is_valid_player_name(nm) and u not in seen_fb:
                seen_fb.add(u)
                t2_xi.append({"name": nm, "role": "Bowler", "jersey": "—", "isCaptain": False, "isViceCaptain": False, "photoUrl": lookup_photo(u), "profileUrl": "", "stats": {}})
        data["xi"] = {t1_key: t1_xi[:11], t2_key: t2_xi[:11]}

    data["runGraph"] = {
        "team1": list(RUN_GRAPH_HISTORY["team1_overs"]),
        "team2": list(RUN_GRAPH_HISTORY["team2_overs"]),
    }
    data["source_url"] = CONFIG["crex_url"]
    data["updated_at"] = time.strftime("%H:%M:%S")
    return data


def fetch_from_cricketdata_api(player_name):
    """Optional CricketData.org API lookup if CRICKETDATA_API_KEY env var is set."""
    api_key = CONFIG.get("cricketdata_api_key")
    if not api_key or not REQUESTS_OK:
        return None
    try:
        r = requests.get(
            "https://api.cricapi.com/v1/players",
            params={"apikey": api_key, "offset": 0, "search": player_name},
            timeout=8,
        )
        if r.status_code != 200:
            return None
        matches = (r.json() or {}).get("data") or []
        if not matches:
            return None
        pid = matches[0].get("id")
        if not pid:
            return None
        info_r = requests.get(
            "https://api.cricapi.com/v1/players_info",
            params={"apikey": api_key, "id": pid},
            timeout=8,
        )
        if info_r.status_code != 200:
            return None
        info = (info_r.json() or {}).get("data") or {}
        profile = {
            "name": info.get("name") or player_name,
            "country": info.get("country") or "N/A",
            "role": info.get("role") or "N/A",
            "battingStyle": info.get("battingStyle") or "N/A",
            "bowlingStyle": info.get("bowlingStyle") or "N/A",
            "dob": info.get("dateOfBirth") or "N/A",
            "photoUrl": info.get("playerImg") or "",
            "stats": {
                "T20": empty_format_stats(),
                "ODI": empty_format_stats(),
                "TEST": empty_format_stats(),
            },
        }
        key_map = {
            "m": "matches", "inn": "innings", "runs": "runs", "hs": "highScore",
            "avg": "average", "sr": "strikeRate", "50s": "fifties", "100s": "hundreds",
            "wkts": "wickets", "bbi": "bestBowling", "econ": "economy",
        }
        for s in info.get("stats") or []:
            mt = str(s.get("matchtype") or "").lower()
            fmt = "T20" if "t20" in mt else ("ODI" if "odi" in mt else ("TEST" if "test" in mt else ""))
            if not fmt:
                continue
            stat_name = str(s.get("stat") or "").strip().lower()
            mapped = key_map.get(stat_name)
            if mapped and s.get("value") not in (None, ""):
                profile["stats"][fmt][mapped] = str(s["value"])
        return profile
    except Exception as exc:
        print(f"[WARN] CricketData API failed for {player_name}: {exc}")
        return None


def fetch_crex_player_profile(profile_url, fallback_name):
    """Scrape real player bio + career stats directly from CREX player profile URL if available."""
    if not profile_url or not REQUESTS_OK or "crex.live" not in profile_url:
        return None
    try:
        r = requests.get(profile_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
        if r.status_code != 200:
            return None
        soup = BeautifulSoup(r.text, "html.parser")
        txt = soup.get_text(" ", strip=True)
        prof = {
            "name": fallback_name,
            "country": "N/A",
            "role": "N/A",
            "battingStyle": "N/A",
            "bowlingStyle": "N/A",
            "dob": "N/A",
            "photoUrl": "",
            "stats": {
                "T20": empty_format_stats(),
                "ODI": empty_format_stats(),
                "TEST": empty_format_stats(),
            },
        }
        img = soup.select_one(".player-img img, .profile-img img, img[class*='player']")
        if img:
            prof["photoUrl"] = abs_img_url(img.get("src") or img.get("data-src"))
        m_bat = re.search(r"Batting\s*Style[:\s]+([A-Za-z\s\-]+?)(?:\s+Bowling|\s+Role|\s+Born|$)", txt, re.I)
        m_bowl = re.search(r"Bowling\s*Style[:\s]+([A-Za-z\s\-]+?)(?:\s+Role|\s+Born|\s+Batting|$)", txt, re.I)
        m_dob = re.search(r"(?:Born|Date of Birth)[:\s]+([A-Za-z0-9,\s\-]+?\d{4})", txt, re.I)
        if m_bat:
            prof["battingStyle"] = m_bat.group(1).strip()[:32]
        if m_bowl:
            prof["bowlingStyle"] = m_bowl.group(1).strip()[:32]
        if m_dob:
            prof["dob"] = m_dob.group(1).strip()[:28]

        # Parse any career stat tables containing T20 / ODI / TEST rows
        for tr in soup.select("table tr"):
            cells = [c.get_text(" ", strip=True) for c in tr.select("th, td")]
            if len(cells) < 4:
                continue
            row_lbl = cells[0].upper()
            fmt = "T20" if "T20" in row_lbl else ("ODI" if "ODI" in row_lbl else ("TEST" if "TEST" in row_lbl else ""))
            if not fmt:
                continue
            headers = [th.get_text(" ", strip=True).lower() for th in tr.find_parent("table").select("thead th")]
            for idx, val in enumerate(cells[1:], start=1):
                if not val or val == "-":
                    continue
                h = headers[idx] if idx < len(headers) else ""
                if h in ("m", "mat", "matches"):
                    prof["stats"][fmt]["matches"] = val
                elif h in ("inn", "inns", "innings"):
                    prof["stats"][fmt]["innings"] = val
                elif h in ("r", "runs"):
                    prof["stats"][fmt]["runs"] = val
                elif h in ("hs", "high"):
                    prof["stats"][fmt]["highScore"] = val
                elif h in ("avg", "ave"):
                    prof["stats"][fmt]["average"] = val
                elif h in ("sr", "s/r"):
                    prof["stats"][fmt]["strikeRate"] = val
                elif "50" in h:
                    prof["stats"][fmt]["fifties"] = val
                elif "100" in h:
                    prof["stats"][fmt]["hundreds"] = val
                elif h in ("w", "wkts", "wickets"):
                    prof["stats"][fmt]["wickets"] = val
                elif h in ("bb", "bbi", "best"):
                    prof["stats"][fmt]["bestBowling"] = val
                elif h in ("eco", "econ", "er"):
                    prof["stats"][fmt]["economy"] = val
        return prof
    except Exception as exc:
        print(f"[WARN] CREX player profile scrape failed for {fallback_name}: {exc}")
        return None


def _extract_xi_cards_from_html(html_text, fallback_photos=None):
    soup = BeautifulSoup(html_text, "html.parser")
    out = []
    seen = set()
    photos = dict(fallback_photos or {})
    for card in soup.select(".playingxi-card, .squad-player, .player-card, .xi-player, [class*='playing-xi'] [class*='player'], [class*='squad'] [class*='player']"):
        nm_el = card.select_one(".player-name, .p-name, .name") or card
        raw_nm = nm_el.get_text(" ", strip=True)
        full_txt = card.get_text(" ", strip=True)
        is_c = bool(re.search(r"\(\s*C\s*\)|\bCAPT(?:AIN)?\b", full_txt, re.I) or card.select_one(".captain-badge, .c-badge"))
        is_vc = bool(re.search(r"\(\s*VC\s*\)", full_txt, re.I) or card.select_one(".vc-badge"))
        role_el = card.select_one(".player-role, .role, .p-role")
        role = normalize_role(role_el.get_text(" ", strip=True) if role_el else full_txt)
        clean_nm = re.sub(r"[\u2708\ufe0f✈]+", " ", raw_nm)
        clean_nm = re.sub(r"\(\s*(?:C|VC|WK|IMP|SUB)\s*\)", " ", clean_nm, flags=re.I)
        clean_nm = re.sub(
            r"\b(?:batting\s+|bowling\s+)?(?:all[-\s]?rounder|wk[-\s]?batter|wicket[-\s]?keeper|bat(?:ter|sman)|bowler|captain|vice[-\s]?captain|spin|pace|fast|medium)\b",
            " ", clean_nm, flags=re.I
        )
        clean_nm = re.sub(r"\s+", " ", clean_nm.replace("*", "")).strip(" -|•,")
        u = clean_nm.upper()
        if not is_valid_player_name(clean_nm) or u in seen:
            continue
        seen.add(u)
        img_el = card.select_one("img")
        purl = abs_img_url((img_el.get("src") or img_el.get("data-src") or img_el.get("ng-src") or img_el.get("data-lazy-src")) if img_el else "")
        if purl and any(b in purl.lower() for b in ("flag", "team", "logo", "banner", "placeholder")):
            purl = ""
        if purl:
            photos[u] = purl
        link_el = card if card.name == "a" else card.select_one("a[href]")
        out.append({
            "name": clean_nm,
            "role": role,
            "jersey": "—",
            "isCaptain": is_c,
            "isViceCaptain": is_vc,
            "photoUrl": purl or photos.get(u, ""),
            "profileUrl": abs_url(link_el.get("href")) if (link_el and link_el.get("href")) else "",
            "stats": {},
        })
        if len(out) >= 11:
            break
    return out, photos


def fetch_full_playing_xi_from_crex(browser, url):
    """Open CREX Match info tab once per match URL to grab both teams' 11 + 11 Playing XI with photos."""
    xi1, xi2, photos = [], [], {}
    info_page = None
    try:
        info_page = browser.new_page(viewport={"width": 1280, "height": 900})
        info_page.goto(url, wait_until="domcontentloaded", timeout=25000)
        time.sleep(2.2)
        # Click "Match info" tab if present
        for sel in ("a:has-text('Match info')", "button:has-text('Match info')", "div:has-text('Match info')", "span:has-text('Match info')"):
            loc = info_page.locator(sel).first
            if loc.count() > 0:
                try:
                    loc.click(timeout=2500)
                    time.sleep(1.8)
                    break
                except Exception:
                    pass
        # Team 1 Playing XI
        xi1, photos = _extract_xi_cards_from_html(info_page.content(), photos)
        # Try clicking Team 2 toggle/tab inside Playing XI / Squad section
        team_btns = info_page.locator(".playing-xi-wrapper button, .squad-tab, [class*='team-tab'], .playingxi-team-tab, .team-btn")
        if team_btns.count() >= 2:
            try:
                team_btns.nth(1).click(timeout=2500)
                time.sleep(1.4)
                xi2, photos = _extract_xi_cards_from_html(info_page.content(), photos)
                if xi2 and xi1 and {p["name"].upper() for p in xi2} == {p["name"].upper() for p in xi1}:
                    xi2 = []
            except Exception:
                pass
        print(f"[INFO] Match info XI cached: Team1={len(xi1)}, Team2={len(xi2)}, Photos={len(photos)}")
    except Exception as exc:
        print(f"[WARN] Full XI fetch skipped: {exc}")
    finally:
        if info_page:
            try:
                info_page.close()
            except Exception:
                pass
    FULL_XI_CACHE["url"] = url
    FULL_XI_CACHE["xi1"] = xi1
    FULL_XI_CACHE["xi2"] = xi2
    FULL_XI_CACHE["photos"] = photos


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
                    threading.Thread(target=lambda: None, daemon=True)
                    fetch_full_playing_xi_from_crex(browser, url)
                html = page.content()
                parsed = parse_crex_html(html, url)
                # Fast non-blocking background refresh: Scorecard every 2s, Points Table every 15s
                now_ts = time.time()
                if CRICBUZZ_XI_CACHE.get("sc_crex_url") and (now_ts - CRICBUZZ_XI_CACHE.get("sc_updated_at", 0) > 2) and not CRICBUZZ_XI_CACHE.get("_sc_busy"):
                    CRICBUZZ_XI_CACHE["_sc_busy"] = True
                    _scc_u = CRICBUZZ_XI_CACHE["sc_crex_url"]
                    def _bg_scc(_u=_scc_u):
                        try:
                            fetch_crex_scorecard_only(_u)
                        finally:
                            CRICBUZZ_XI_CACHE["_sc_busy"] = False
                    threading.Thread(target=_bg_scc, daemon=True).start()
                elif CRICBUZZ_XI_CACHE.get("scorecard_url") and (now_ts - CRICBUZZ_XI_CACHE.get("sc_updated_at", 0) > 2) and not CRICBUZZ_XI_CACHE.get("_sc_busy"):
                    CRICBUZZ_XI_CACHE["_sc_busy"] = True
                    _sc_u = CRICBUZZ_XI_CACHE["scorecard_url"]
                    def _bg_sc(_u=_sc_u):
                        try:
                            fetch_cricbuzz_scorecard_and_table(_u, fetch_table=False)
                        finally:
                            CRICBUZZ_XI_CACHE["_sc_busy"] = False
                    threading.Thread(target=_bg_sc, daemon=True).start()
                if CRICBUZZ_XI_CACHE.get("points_url") and (now_ts - CRICBUZZ_XI_CACHE.get("pts_updated_at", 0) > 15) and not CRICBUZZ_XI_CACHE.get("_pts_busy"):
                    CRICBUZZ_XI_CACHE["_pts_busy"] = True
                    _pt_u = CRICBUZZ_XI_CACHE["points_url"]
                    def _bg_pt(_u=_pt_u):
                        try:
                            fetch_generic_points_table(_u)
                        finally:
                            CRICBUZZ_XI_CACHE["_pts_busy"] = False
                    threading.Thread(target=_bg_pt, daemon=True).start()
                if CRICBUZZ_XI_CACHE.get("battingRows"):
                    parsed["battingRows"] = list(CRICBUZZ_XI_CACHE["battingRows"])
                    parsed["extrasText"] = CRICBUZZ_XI_CACHE.get("extrasText", "")
                    parsed["totalText"] = CRICBUZZ_XI_CACHE.get("totalText", "")
                    parsed["yetToBat"] = list(CRICBUZZ_XI_CACHE.get("yetToBat") or [])
                if CRICBUZZ_XI_CACHE.get("bowlingRows"):
                    parsed["bowlingRows"] = list(CRICBUZZ_XI_CACHE["bowlingRows"])
                if CRICBUZZ_XI_CACHE.get("pointsRows"):
                    parsed["pointsRows"] = list(CRICBUZZ_XI_CACHE["pointsRows"])

                # Merge cached full 11+11 Playing XI + harvested photos on every tick
                if CRICBUZZ_XI_CACHE.get("xi1") or CRICBUZZ_XI_CACHE.get("xi2"):
                    if CRICBUZZ_XI_CACHE.get("url") and (time.time() - CRICBUZZ_XI_CACHE.get("updated_at", 0) > 30) and not CRICBUZZ_XI_CACHE.get("_xi_busy"):
                        CRICBUZZ_XI_CACHE["_xi_busy"] = True
                        _xi_u = CRICBUZZ_XI_CACHE["url"]
                        def _bg_xi(_u=_xi_u):
                            try:
                                fetch_cricbuzz_playing_xi(_u)
                            finally:
                                CRICBUZZ_XI_CACHE["_xi_busy"] = False
                        threading.Thread(target=_bg_xi, daemon=True).start()
                    if CRICBUZZ_XI_CACHE.get("photos"):
                        merged_cp = dict(CRICBUZZ_XI_CACHE["photos"])
                        merged_cp.update(parsed.get("playerPhotos") or {})
                        parsed["playerPhotos"] = merged_cp
                    t1_ck = parsed["team1"].get("abbr") or "T1"
                    t2_ck = parsed["team2"].get("abbr") or "T2"
                    parsed["xi"] = {
                        t1_ck: list(CRICBUZZ_XI_CACHE.get("xi1") or []),
                        t2_ck: list(CRICBUZZ_XI_CACHE.get("xi2") or []),
                    }
                elif FULL_XI_CACHE.get("url") == url:
                    if FULL_XI_CACHE.get("photos"):
                        merged_p = dict(FULL_XI_CACHE["photos"])
                        merged_p.update(parsed.get("playerPhotos") or {})
                        parsed["playerPhotos"] = merged_p
                    t1_k = parsed["team1"].get("abbr") or "T1"
                    t2_k = parsed["team2"].get("abbr") or "T2"
                    xi_m = dict(parsed.get("xi") or {})
                    if len(FULL_XI_CACHE.get("xi1") or []) >= len(xi_m.get(t1_k) or []):
                        xi_m[t1_k] = list(FULL_XI_CACHE["xi1"])
                    if len(FULL_XI_CACHE.get("xi2") or []) >= len(xi_m.get(t2_k) or []):
                        xi_m[t2_k] = list(FULL_XI_CACHE["xi2"])
                    if xi_m:
                        parsed["xi"] = xi_m
                LATEST_DATA.update(parsed)
            except Exception as exc:
                print(f"[ERR] Scrape failed: {exc}")
            time.sleep(CONFIG["poll_seconds"])


@app.route("/")
def serve_overlay():
    return send_from_directory(".", "index.html")


@app.route("/api/score")
def get_score():
    return jsonify(LATEST_DATA)


@app.route("/api/playing-xi")
def get_playing_xi():
    t1_key = LATEST_DATA["team1"].get("abbr") or "T1"
    t2_key = LATEST_DATA["team2"].get("abbr") or "T2"
    xi_map = LATEST_DATA.get("xi") or {}
    return jsonify({
        "team1": LATEST_DATA["team1"],
        "team2": LATEST_DATA["team2"],
        "xi1": xi_map.get(t1_key, []),
        "xi2": xi_map.get(t2_key, []),
        "source_url": CONFIG["crex_url"],
        "updated_at": LATEST_DATA.get("updated_at", ""),
    })


@app.route("/api/player-profile")
def get_player_profile():
    name = (request.args.get("name") or "").strip()
    team = (request.args.get("team") or "N/A").strip()
    role = (request.args.get("role") or "N/A").strip()
    profile_url = (request.args.get("profileUrl") or "").strip()
    if not name:
        return jsonify({"ok": False, "error": "Missing player name"}), 400

    cache_key = name.upper()
    if cache_key in PLAYER_PROFILE_CACHE:
        return jsonify({"ok": True, "profile": PLAYER_PROFILE_CACHE[cache_key]})

    # 1. Try optional CricketData.org API (if CRICKETDATA_API_KEY is configured)
    api_prof = fetch_from_cricketdata_api(name)
    # 2. Try live CREX player profile page (if profileUrl was extracted)
    crex_prof = fetch_crex_player_profile(profile_url, name) if not api_prof else None

    result = api_prof or crex_prof or {
        "name": name,
        "country": team,
        "role": role,
        "battingStyle": "N/A",
        "bowlingStyle": "N/A",
        "dob": "N/A",
        "photoUrl": LATEST_DATA.get("playerPhotos", {}).get(cache_key, ""),
        "stats": {
            "T20": empty_format_stats(),
            "ODI": empty_format_stats(),
            "TEST": empty_format_stats(),
        },
        "note": "Configure CRICKETDATA_API_KEY for full career statistics." if not CONFIG.get("cricketdata_api_key") else "Career statistics unavailable for this player.",
    }
    result["team"] = team
    if result.get("country") in ("", "N/A", None):
        result["country"] = team
    if result.get("role") in ("", "N/A", None):
        result["role"] = role
    if not result.get("photoUrl"):
        result["photoUrl"] = LATEST_DATA.get("playerPhotos", {}).get(cache_key, "")

    # Cache only if we got real data (so later API key / retry can refresh empty ones)
    if api_prof or crex_prof:
        PLAYER_PROFILE_CACHE[cache_key] = result
    return jsonify({"ok": True, "profile": result})



def normalize_cricbuzz_squads_url(url):
    u = (url or "").strip()
    m = re.search(
        r"cricbuzz\.com/(?:live-cricket-scores|cricket-scores|live-cricket-scorecard|cricket-match-facts|cricket-match-squads|cricket-commentary)/(\d+)(?:/([^?#]+))?",
        u,
        re.I,
    )
    if not m:
        return u
    return f"https://www.cricbuzz.com/cricket-match-squads/{m.group(1)}/{(m.group(2) or 'match').strip('/')}"


def fetch_cricbuzz_playing_xi(url):
    if not REQUESTS_OK:
        return {"ok": False, "error": "requests library not installed"}
    squads_url = normalize_cricbuzz_squads_url(url)
    try:
        r = requests.get(squads_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
        if r.status_code != 200:
            return {"ok": False, "error": f"Cricbuzz HTTP {r.status_code}"}
        soup = BeautifulSoup(r.text, "html.parser")
    except Exception as exc:
        return {"ok": False, "error": str(exc)}

    crex_photos = dict(LATEST_DATA.get("playerPhotos") or {})

    def find_crex_photo(name_u):
        if name_u in crex_photos:
            return crex_photos[name_u]
        parts = name_u.split()
        last = parts[-1] if parts else ""
        if len(last) >= 4:
            for k, v in crex_photos.items():
                if name_u in k or k in name_u or k.split()[-1] == last:
                    return v
        return ""

    def parse_links(links, limit=11):
        out, seen = [], set()
        for a in links:
            txt = a.get_text(" ", strip=True)
            is_c = bool(re.search(r"\(\s*C\s*\)|\bCaptain\b", txt, re.I))
            is_vc = bool(re.search(r"\(\s*VC\s*\)", txt, re.I))
            nm_el = a.select_one(".cb-font-16, .cb-font-14, .font-medium, div:first-child")
            raw_nm = nm_el.get_text(" ", strip=True) if nm_el else txt
            clean_nm = re.sub(r"\(\s*(?:C|VC|WK|RP|SUB)\s*\)", " ", raw_nm, flags=re.I)
            clean_nm = re.sub(
                r"\b(?:batting\s+|bowling\s+)?(?:all[-\s]?rounder|wk[-\s]?batter|wicket[-\s]?keeper|bat(?:ter|sman)|bowler|captain|vice[-\s]?captain)\b",
                " ",
                clean_nm,
                flags=re.I,
            )
            clean_nm = re.sub(r"\s+", " ", clean_nm).strip(" -|•,")
            u = clean_nm.upper()
            if not clean_nm or len(clean_nm) < 3 or len(clean_nm) > 40 or u in seen or u in ("HOME", "SERIES", "MATCHES", "TEAMS", "RANKINGS", "VIDEOS", "NEWS"):
                continue
            seen.add(u)
            img = a.select_one("img")
            purl = ""
            if img:
                s = (img.get("src") or img.get("data-src") or img.get("source") or "").strip()
                if s.startswith("//"):
                    s = "https:" + s
                # Filter out Cricbuzz default grey-circle placeholder images (c182026 / c170661 / default / placeholder)
                sl = s.lower()
                if s.startswith("http") and not any(b in sl for b in ("placeholder", "default", "c182026", "c170661", "blank", "no-image")):
                    # Upgrade tiny 40x40 Cricbuzz thumbnails to 192x192 crisp avatars
                    purl = re.sub(r"/v1/\d+x\d+/", "/v1/192x192/", s)
            if not purl:
                purl = find_crex_photo(u)
            href = a.get("href") or ""
            if href.startswith("/"):
                href = "https://www.cricbuzz.com" + href
            if not purl and href.startswith("http") and "/profiles/" in href:
                cached = PLAYER_PROFILE_CACHE.get(u)
                if cached and cached.get("photoUrl"):
                    purl = cached["photoUrl"]
                elif REQUESTS_OK and len(out) < limit:
                    try:
                        pr = requests.get(href, headers={"User-Agent": "Mozilla/5.0"}, timeout=4)
                        if pr.status_code == 200:
                            psoup = BeautifulSoup(pr.text, "html.parser")
                            og = psoup.select_one('meta[property="og:image"]')
                            cand = (og.get("content") or "").strip() if og else ""
                            if not cand:
                                pim = psoup.select_one("img[src*='/i1/c'], .cb-col img[src*='cricbuzz']")
                                cand = (pim.get("src") or "").strip() if pim else ""
                            if cand.startswith("//"):
                                cand = "https:" + cand
                            cl = cand.lower()
                            if cand.startswith("http") and not any(b in cl for b in ("placeholder", "default", "c182026", "c170661", "blank", "no-image", "cb_logo")):
                                purl = re.sub(r"/v1/\d+x\d+/", "/v1/192x192/", cand)
                    except Exception:
                        pass
            out.append({
                "name": clean_nm,
                "role": normalize_role(txt),
                "jersey": "—",
                "isCaptain": is_c,
                "isViceCaptain": is_vc,
                "photoUrl": purl,
                "profileUrl": href if href.startswith("http") else "",
                "stats": {},
            })
            if len(out) >= limit:
                break
        return out

    def find_cb_playing_xi_columns(sp_doc):
        # 1. Classic Cricbuzz selectors
        lft = sp_doc.select(".cb-play11-lft-col a[href*='/profiles/'], .cb-sqd-lft-col a[href*='/profiles/']")
        rt = sp_doc.select(".cb-play11-rt-col a[href*='/profiles/'], .cb-sqd-rt-col a[href*='/profiles/']")
        if lft and rt:
            return lft, rt
        # 2. Modern Cricbuzz layout: split at "Bench" heading and pair two Playing XI columns
        xi_links_left, xi_links_right = [], []
        grid_parents = []
        for div in sp_doc.select("div.grid, div.flex"):
            children = [c for c in div.find_all("div", recursive=False)]
            if len(children) == 2:
                c0_links = children[0].select("a[href*='/profiles/']")
                c1_links = children[1].select("a[href*='/profiles/']")
                if len(c0_links) >= 11 and len(c1_links) >= 11:
                    grid_parents.append((len(c0_links) + len(c1_links), c0_links, c1_links))
        if grid_parents:
            # Pick the tightest 2-column grid (smallest total links >= 22)
            grid_parents.sort(key=lambda t: t[0])
            return grid_parents[0][1], grid_parents[0][2]
        return [], []

    left, right = find_cb_playing_xi_columns(soup)
    if left and right:
        xi1, xi2 = parse_links(left, limit=11), parse_links(right, limit=11)
    else:
        # Fallback: take ALL /profiles/ links (excluding obvious bench section duplicates), grab up to 22
        raw_links = soup.select("a[href*='/profiles/']")
        all_p = parse_links(raw_links, limit=30)
        xi1, xi2 = all_p[:11], all_p[11:22]

    photos = {p["name"].upper(): p["photoUrl"] for p in (xi1 + xi2) if p.get("photoUrl")}
    t1_k = LATEST_DATA["team1"].get("abbr") or "T1"
    t2_k = LATEST_DATA["team2"].get("abbr") or "T2"
    CRICBUZZ_XI_CACHE.update({
        "url": squads_url,
        "xi1": xi1,
        "xi2": xi2,
        "photos": photos,
        "updated_at": time.time(),
    })
    if xi1 or xi2:
        LATEST_DATA["xi"] = {t1_k: xi1, t2_k: xi2}
        if photos:
            merged = dict(LATEST_DATA.get("playerPhotos") or {})
            merged.update(photos)
            LATEST_DATA["playerPhotos"] = merged
    return {"ok": True, "squads_url": squads_url, "xi1_count": len(xi1), "xi2_count": len(xi2)}



def normalize_cricbuzz_scorecard_url(url):
    u = (url or "").strip()
    m = re.search(
        r"cricbuzz\.com/(?:live-cricket-scores|cricket-scores|live-cricket-scorecard|cricket-match-facts|cricket-match-squads|cricket-commentary)/(\d+)(?:/([^?#]+))?",
        u,
        re.I,
    )
    if not m:
        return ""
    return f"https://www.cricbuzz.com/live-cricket-scorecard/{m.group(1)}/{(m.group(2) or 'match').strip('/')}"


def fetch_cricbuzz_points_table(points_url):
    if not REQUESTS_OK or not points_url:
        return []
    try:
        r = requests.get(points_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
        if r.status_code != 200:
            return []
        soup = BeautifulSoup(r.text, "html.parser")
    except Exception:
        return []

    rows_out = []
    cur_group = ""
    t1_ab = (LATEST_DATA.get("team1", {}).get("abbr") or "").upper()
    t2_ab = (LATEST_DATA.get("team2", {}).get("abbr") or "").upper()

    for tbl in soup.select("table"):
        for tr in tbl.select("tr"):
            cells = [c.get_text(" ", strip=True) for c in tr.select("th, td")]
            if not cells:
                continue
            head_u = cells[0].upper()
            # Detect group header row (e.g. "GROUP A", "GROUP B")
            if ("GROUP" in head_u or "POOL" in head_u or "ELITE" in head_u) and len(cells) >= 3 and any(c.upper() == "PTS" for c in cells):
                cur_group = cells[0].strip()
                continue
            if head_u in ("TEAMS", "TEAM", "POS", "#") or any(c.upper() == "PTS" for c in cells[:3]):
                continue
            # Cricbuzz points table rows have [Team, P, W, L, T/NR, PTS, NRR] (or with rank prefix)
            nums = [c for c in cells if re.fullmatch(r"[+-]?\d+(?:\.\d+)?", c.strip())]
            if len(nums) >= 5:
                # Extract team name/code (first non-numeric cell > 1 char)
                team_raw = next((c for c in cells if re.search(r"[A-Za-z]{2,}", c)), "")
                if not team_raw:
                    continue
                team_code = re.sub(r"\s+", " ", team_raw).strip()
                # Shorten common Cricbuzz suffix tokens
                team_short = team_code.split()[0].upper()[:6]
                # Try mapping positional cols after team
                ti = next((i for i, c in enumerate(cells) if c == team_raw), 0)
                vals = [c.strip() for c in cells[ti + 1:] if re.fullmatch(r"[+-]?\d+(?:\.\d+)?", c.strip())]
                if len(vals) >= 6:
                    p, w, l, nr, pts, nrr = vals[0], vals[1], vals[2], vals[3], vals[4], vals[5]
                elif len(vals) == 5:
                    p, w, l, nr, pts, nrr = vals[0], vals[1], vals[2], "0", vals[3], vals[4]
                else:
                    continue
                rank = str(len([x for x in rows_out if (x[9] if len(x) > 9 else "") == cur_group]) + 1)
                is_playing = bool(team_short and (team_short == t1_ab or team_short == t2_ab))
                rows_out.append([rank, team_short, p, w, l, nr, pts, nrr, is_playing, cur_group])

    if rows_out:
        CRICBUZZ_XI_CACHE["points_url"] = points_url
        CRICBUZZ_XI_CACHE["pointsRows"] = rows_out
        CRICBUZZ_XI_CACHE["pts_updated_at"] = time.time()
        LATEST_DATA["pointsRows"] = rows_out
    return rows_out


def fetch_cricbuzz_scorecard_and_table(url, fetch_table=True):
    if not REQUESTS_OK:
        return {"sc_ok": False, "bat": 0, "bowl": 0, "pts": 0}
    u = (url or "").strip()
    pts_url = u if "points-table" in u.lower() else ""
    sc_url = normalize_cricbuzz_scorecard_url(u)

    bat_rows, bowl_rows, ytb_names = [], [], []
    extras_txt, total_txt = "", ""

    if sc_url:
        try:
            r = requests.get(sc_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
            if r.status_code == 200:
                soup = BeautifulSoup(r.text, "html.parser")
                if not pts_url:
                    pt_a = soup.select_one('a[href*="points-table"]')
                    if pt_a and pt_a.get("href"):
                        ph = pt_a["href"].strip()
                        pts_url = ("https://www.cricbuzz.com" + ph) if ph.startswith("/") else ph

                # Classic Cricbuzz .cb-scrd-itms parser (first active innings)
                inns_blocks = soup.select("div[id^='innings_']")
                target_block = inns_blocks[-1] if inns_blocks else soup
                for row in target_block.select(".cb-scrd-itms"):
                    cols = [c.get_text(" ", strip=True) for c in row.find_all("div", recursive=False)]
                    if not cols:
                        continue
                    c0 = cols[0].strip()
                    c0u = c0.upper()
                    if c0u == "EXTRAS" and len(cols) >= 2:
                        extras_txt = " ".join(x for x in cols[1:] if x).strip()
                        continue
                    if c0u == "TOTAL" and len(cols) >= 2:
                        total_txt = " ".join(x for x in cols[1:] if x).strip()
                        continue
                    if "YET TO BAT" in c0u:
                        for a in row.select("a"):
                            nm = a.get_text(" ", strip=True)
                            if nm and nm not in ytb_names:
                                ytb_names.append(nm)
                        continue
                    # Batting row: [Batter, Dismissal, R, B, 4s, 6s, SR]
                    if len(cols) >= 6 and re.fullmatch(r"\d+", cols[2] or "") and re.fullmatch(r"\d+", cols[3] or ""):
                        is_no = bool(re.search(r"not out|batting", cols[1] or "", re.I))
                        bat_rows.append([c0, "NOT OUT" if is_no else cols[1], "", cols[2], is_no, cols[3], cols[4] or "--", cols[5] or "--", cols[6] if len(cols) > 6 else "--"])
                    # Bowling row: [Bowler, O, M, R, W, NB, WD, ECO]
                    elif len(cols) >= 5 and re.fullmatch(r"[\d.]+", cols[1] or "") and re.fullmatch(r"\d+", cols[2] or ""):
                        eco = cols[7] if len(cols) >= 8 else (cols[5] if len(cols) > 5 else "--")
                        bowl_rows.append([c0, cols[1], cols[2], cols[3], cols[4], eco])

                # Fallback HTML <table> parser for newer Cricbuzz markup
                if not bat_rows:
                    for tbl in soup.select("table"):
                        ths = [th.get_text(" ", strip=True).upper() for th in tbl.select("thead th, tr:first-child th")]
                        if "BATTER" in ths or "BATSMAN" in ths or ("R" in ths and "B" in ths and "SR" in ths):
                            for tr in tbl.select("tr"):
                                tds = [td.get_text(" ", strip=True) for td in tr.select("td")]
                                if len(tds) >= 5 and re.fullmatch(r"\d+", tds[2] or ""):
                                    is_no = bool(re.search(r"not out|batting", tds[1] or "", re.I))
                                    bat_rows.append([tds[0], "NOT OUT" if is_no else tds[1], "", tds[2], is_no, tds[3], tds[4], tds[5] if len(tds) > 5 else "--", tds[6] if len(tds) > 6 else "--"])
                        elif "BOWLER" in ths or ("O" in ths and "W" in ths):
                            for tr in tbl.select("tr"):
                                tds = [td.get_text(" ", strip=True) for td in tr.select("td")]
                                if len(tds) >= 5 and re.fullmatch(r"[\d.]+", tds[1] or ""):
                                    bowl_rows.append([tds[0], tds[1], tds[2], tds[3], tds[4], tds[5] if len(tds) > 5 else "--"])

                if bat_rows or bowl_rows:
                    CRICBUZZ_XI_CACHE["scorecard_url"] = sc_url
                    CRICBUZZ_XI_CACHE["sc_updated_at"] = time.time()
                    if bat_rows:
                        CRICBUZZ_XI_CACHE["battingRows"] = bat_rows
                        CRICBUZZ_XI_CACHE["extrasText"] = extras_txt
                        CRICBUZZ_XI_CACHE["totalText"] = total_txt
                        CRICBUZZ_XI_CACHE["yetToBat"] = ytb_names
                        LATEST_DATA["battingRows"] = bat_rows
                        LATEST_DATA["extrasText"] = extras_txt
                        LATEST_DATA["totalText"] = total_txt
                        LATEST_DATA["yetToBat"] = ytb_names
                    if bowl_rows:
                        CRICBUZZ_XI_CACHE["bowlingRows"] = bowl_rows
                        LATEST_DATA["bowlingRows"] = bowl_rows
        except Exception as exc:
            print(f"[WARN] Cricbuzz scorecard fetch error: {exc}")

    pts_rows = fetch_cricbuzz_points_table(pts_url) if (fetch_table and pts_url) else (CRICBUZZ_XI_CACHE.get("pointsRows") or [])
    return {
        "sc_ok": bool(bat_rows or bowl_rows),
        "bat": len(bat_rows),
        "bowl": len(bowl_rows),
        "pts": len(pts_rows),
        "scorecard_url": sc_url,
        "points_url": pts_url,
    }


def fetch_crex_scorecard_only(url):
    if not REQUESTS_OK or not url:
        return {"ok": False, "error": "requests library not installed"}
    try:
        r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
        if r.status_code != 200:
            return {"ok": False, "error": f"CREX HTTP {r.status_code}"}
        parsed = parse_crex_html(r.text, url)
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    bat = list(parsed.get("battingRows") or [])
    bowl = list(parsed.get("bowlingRows") or [])
    if bat:
        CRICBUZZ_XI_CACHE["battingRows"] = bat
        LATEST_DATA["battingRows"] = bat
        if parsed.get("extrasText"):
            CRICBUZZ_XI_CACHE["extrasText"] = parsed["extrasText"]
            LATEST_DATA["extrasText"] = parsed["extrasText"]
        if parsed.get("totalText"):
            CRICBUZZ_XI_CACHE["totalText"] = parsed["totalText"]
            LATEST_DATA["totalText"] = parsed["totalText"]
    if bowl:
        CRICBUZZ_XI_CACHE["bowlingRows"] = bowl
        LATEST_DATA["bowlingRows"] = bowl
    if bat or bowl:
        CRICBUZZ_XI_CACHE["sc_crex_url"] = url
        CRICBUZZ_XI_CACHE["sc_updated_at"] = time.time()
    return {"ok": bool(bat or bowl), "bat": len(bat), "bowl": len(bowl)}


def fetch_generic_points_table(url):
    if not REQUESTS_OK or not url:
        return []
    if "cricbuzz.com" in url.lower():
        return fetch_cricbuzz_points_table(url)
    try:
        r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
        if r.status_code != 200:
            return []
        soup = BeautifulSoup(r.text, "html.parser")
    except Exception:
        return []
    rows_out = []
    cur_group = ""
    t1_ab = (LATEST_DATA.get("team1", {}).get("abbr") or "").upper()
    t2_ab = (LATEST_DATA.get("team2", {}).get("abbr") or "").upper()
    for tbl in soup.select("table"):
        for tr in tbl.select("tr"):
            cells = [c.get_text(" ", strip=True) for c in tr.select("th, td")]
            if not cells:
                continue
            head_u = cells[0].upper()
            if ("GROUP" in head_u or "POOL" in head_u) and len(cells) >= 3:
                cur_group = cells[0].strip()
                continue
            if head_u in ("TEAMS", "TEAM", "POS", "#"):
                continue
            nums = [c for c in cells if re.fullmatch(r"[+-]?\d+(?:\.\d+)?", c.strip())]
            if len(nums) >= 5:
                team_raw = next((c for c in cells if re.search(r"[A-Za-z]{2,}", c)), "")
                if not team_raw:
                    continue
                team_short = re.sub(r"\s+", " ", team_raw).strip().split()[0].upper()[:6]
                ti = next((i for i, c in enumerate(cells) if c == team_raw), 0)
                vals = [c.strip() for c in cells[ti + 1:] if re.fullmatch(r"[+-]?\d+(?:\.\d+)?", c.strip())]
                if len(vals) >= 6:
                    p, w, l, nr, pts, nrr = vals[0], vals[1], vals[2], vals[3], vals[4], vals[5]
                elif len(vals) == 5:
                    p, w, l, nr, pts, nrr = vals[0], vals[1], vals[2], "0", vals[3], vals[4]
                else:
                    continue
                rank = str(len([x for x in rows_out if (x[9] if len(x) > 9 else "") == cur_group]) + 1)
                is_playing = bool(team_short and (team_short == t1_ab or team_short == t2_ab))
                rows_out.append([rank, team_short, p, w, l, nr, pts, nrr, is_playing, cur_group])
    if rows_out:
        CRICBUZZ_XI_CACHE["points_url"] = url
        CRICBUZZ_XI_CACHE["pointsRows"] = rows_out
        CRICBUZZ_XI_CACHE["pts_updated_at"] = time.time()
        LATEST_DATA["pointsRows"] = rows_out
    return rows_out


@app.route("/api/set_scorecard_url", methods=["POST"])
def set_scorecard_url():
    url = ((request.get_json(silent=True) or {}).get("url") or "").strip()
    if not url.startswith("http"):
        return jsonify({"ok": False, "error": "Provide valid Cricbuzz or CREX URL"}), 400
    if "cricbuzz.com" in url.lower():
        CRICBUZZ_XI_CACHE["sc_crex_url"] = ""
        res = fetch_cricbuzz_scorecard_and_table(url, fetch_table=False)
        return jsonify({"ok": res.get("sc_ok", False), "bat": res.get("bat", 0), "bowl": res.get("bowl", 0), "source": "CB"}), (200 if res.get("sc_ok") else 502)
    elif "crex." in url.lower():
        CRICBUZZ_XI_CACHE["scorecard_url"] = ""
        res = fetch_crex_scorecard_only(url)
        res["source"] = "CREX"
        return jsonify(res), (200 if res.get("ok") else 502)
    return jsonify({"ok": False, "error": "Use a cricbuzz.com or crex.live URL"}), 400


@app.route("/api/set_table_url", methods=["POST"])
def set_table_url():
    url = ((request.get_json(silent=True) or {}).get("url") or "").strip()
    if not url.startswith("http"):
        return jsonify({"ok": False, "error": "Provide valid Cricbuzz or CREX URL"}), 400
    if "cricbuzz.com" in url.lower() or "crex." in url.lower():
        rows = fetch_generic_points_table(url)
        src = "CB" if "cricbuzz.com" in url.lower() else "CREX"
        return jsonify({"ok": bool(rows), "pts": len(rows), "source": src}), (200 if rows else 502)
    return jsonify({"ok": False, "error": "Use a cricbuzz.com or crex.live URL"}), 400


@app.route("/api/set_cricbuzz_url", methods=["POST"])
def set_cricbuzz_url():
    url = ((request.get_json(silent=True) or {}).get("url") or "").strip()
    if not url or "cricbuzz.com" not in url.lower():
        return jsonify({"ok": False, "error": "Provide valid Cricbuzz match or points-table URL"}), 400
    if "points-table" in url.lower():
        pts_rows = fetch_cricbuzz_points_table(url)
        return jsonify({"ok": bool(pts_rows), "pts_count": len(pts_rows), "points_url": url}), (200 if pts_rows else 502)
    res = fetch_cricbuzz_playing_xi(url)
    extra = fetch_cricbuzz_scorecard_and_table(url, fetch_table=True)
    res["sc_bat_count"] = extra.get("bat", 0)
    res["sc_bowl_count"] = extra.get("bowl", 0)
    res["pts_count"] = extra.get("pts", 0)
    res["ok"] = bool(res.get("ok") or extra.get("sc_ok") or extra.get("pts", 0) > 0)
    return jsonify(res), (200 if res.get("ok") else 502)


@app.route("/api/set_url", methods=["POST"])
def set_url():
    body = request.get_json(silent=True) or {}
    url = body.get("url", "").strip()
    if not url.startswith("http"):
        return jsonify({"ok": False, "error": "Provide valid https://crex.live/... URL"}), 400
    CONFIG["crex_url"] = url
    LATEST_DATA["bat1"]["photoUrl"] = ""
    LATEST_DATA["bat2"]["photoUrl"] = ""
    LATEST_DATA["bowler"]["photoUrl"] = ""
    LATEST_DATA["playerPhotos"] = {}
    BAT_BOUNDARY_CACHE.clear()
    FULL_XI_CACHE.update({"url": "", "xi1": [], "xi2": [], "photos": {}})
    return jsonify({"ok": True, "url": url})


if __name__ == "__main__":
    threading.Thread(target=scraper_loop, daemon=True).start()
    port = int(os.environ.get("PORT", 5000))
    print(f"[INFO] Auto-sync CREX server running on http://localhost:{port} (every 1s)")
    app.run(host="0.0.0.0", port=port, debug=False)
