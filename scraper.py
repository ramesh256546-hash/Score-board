"""
CREX Live Cricket Scoreboard + Playing XI & Career Stats Backend (Flask + Playwright + BeautifulSoup)
Optional API enrichment: set environment variable CRICKETDATA_API_KEY (from https://cricketdata.org).
Run: python scraper.py
Open: http://localhost:5000
"""
import json
import os
import re
import threading
import time
from datetime import datetime
from urllib.parse import urljoin, quote, unquote, urlparse, parse_qs
from flask import Flask, jsonify, request, send_from_directory, Response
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
IMG_PROXY_CACHE = {}  # {url: (bytes, content_type, ts)}
CB_PROFILE_PHOTO_CACHE = {}  # {profile_url: photo_url}
BAT_BOUNDARY_CACHE = {}
FULL_XI_CACHE = {"url": "", "t1_abbr": "", "t2_abbr": "", "xi1": [], "xi2": [], "photos": {}, "locked": False}
XI_DEBUG = {"status": "not_run", "url": "", "sc_clicked": False, "tabs_found": [], "xi1_count": 0, "xi2_count": 0, "error": "", "updated_at": ""}
CRICBUZZ_XI_CACHE = {
    "url": "", "scorecard_url": "", "points_url": "",
    "t1_name": "", "t1_abbr": "", "t2_name": "", "t2_abbr": "",
    "xi1": [], "xi2": [], "photos": {},
    "battingRows": [], "bowlingRows": [], "extrasText": "", "totalText": "", "yetToBat": [],
    "scorecardInnings": [],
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
    "scorecardInnings": [],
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
    sl = s.lower()
    if s.startswith("data:image/svg") or sl.endswith(".svg") or ".svg?" in sl:
        return ""
    bad_img_tokens = (
        "placeholder", "default", "dummy", "anonymous", "silhouette", "unknown",
        "no-image", "no_image", "no-photo", "no_photo", "nophoto", "noimg",
        "blank", "empty", "missing", "fallback", "avatar", "cb_logo", "cb-logo",
        "cricbuzz_logo", "c182026", "c170661", "c170662", "c182027",
        "player_icon", "player-icon", "profile_icon", "profile-icon", "user_icon", "user-icon",
    )
    if any(tok in sl for tok in bad_img_tokens):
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
        tok = parts[0].upper()
        if "-" in tok:
            return tok[:7].rstrip("-")
        return tok[:4]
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
    if lw_found and re.search(r"[A-Za-z]{2,}", lw_found) and not re.fullmatch(r"[\d\s\-/.()*]+", lw_found):
        data["lastWkt"] = lw_found
    else:
        data["lastWkt"] = "--"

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
    if nb_found and re.search(r"[A-Za-z]{2,}", nb_found) and is_valid_player_name(nb_found):
        data["nextBat"] = nb_found
    else:
        data["nextBat"] = "--"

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
            dismissed_rows = [
                rw for rw in bat_table_rows
                if (not rw[4]) and is_valid_player_name(str(rw[0] or "").replace("*", "").strip())
            ]
            if dismissed_rows:
                last_out = dismissed_rows[-1]
                nm_lo = str(last_out[0]).replace("*", "").strip().upper()
                r_lo = str(last_out[3] or "").strip()
                b_lo = str(last_out[5] or "").strip() if len(last_out) > 5 else ""
                sc_lo = f"{r_lo}({b_lo})" if (b_lo and b_lo != "--" and "(" not in r_lo) else r_lo
                data["lastWkt"] = f"{nm_lo} {sc_lo}".strip()[:36]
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

    # 12. Playing XI is strictly fetched ONCE from the CREX Scorecard page (never from the live page)
    data["xi"] = {}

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


def _is_same_player_name(n1, n2):
    a = re.sub(r"[^A-Z\s]", "", (n1 or "").upper()).split()
    b = re.sub(r"[^A-Z\s]", "", (n2 or "").upper()).split()
    if not a or not b:
        return False
    if a == b:
        return True
    # Match "S HUSSAIN" with "SHAMYL HUSSAIN" (same last name + matching first initial)
    if len(a) >= 2 and len(b) >= 2 and a[-1] == b[-1] and a[0][0] == b[0][0]:
        if len(a[0]) == 1 or len(b[0]) == 1:
            return True
    return False


def _strip_dup_and_staff(players):
    staff_words = ("COACH", "PHYSIO", "TRAINER", "MANAGER", "ANALYST", "MENTOR", "DOCTOR", "MASSEUR", "DIRECTOR", "SELECTOR")
    clean = []
    for p in (players or []):
        nm = (p.get("name") or "").strip()
        u = nm.upper()
        if not nm or any(sw in u for sw in staff_words):
            continue
        dup_idx = -1
        p_url = (p.get("photoUrl") or "").strip()
        for i, ex in enumerate(clean):
            if _is_same_player_name(nm, ex.get("name", "")):
                ex_url = (ex.get("photoUrl") or "").strip()
                # If both have distinct real photo URLs, they are two different players with the same short name (e.g. two "S Khan")
                if p_url and ex_url and p_url != ex_url:
                    continue
                dup_idx = i
                break
        if dup_idx >= 0:
            ex = clean[dup_idx]
            # Keep longer full name and preserve whichever has a real photo
            if len(nm) > len(ex.get("name", "")):
                ex["name"] = nm
            if not ex.get("photoUrl") and p_url:
                ex["photoUrl"] = p_url
            continue
        clean.append(dict(p))
        if len(clean) >= 11:
            break
    return clean



def _extract_crex_scorecard_xi_from_html(html_text, fallback_photos=None):
    """Extract Playing XI names & photos from a CREX Scorecard tab:
    handles both 'PLAYING XI' grid (before inning starts) and batting rows + 'DID NOT BAT' grid.
    """
    soup = BeautifulSoup(html_text, "html.parser")
    photos = dict(fallback_photos or {})
    out = []
    seen = set()

    def _clean_crex_nm(raw):
        nm = (raw or "").split("\n")[0]
        nm = re.sub(r"[\u2708\ufe0f✈]+", " ", nm)
        nm = re.sub(r"\(\s*(?:C|VC|WK|C\s*&\s*WK|WK\s*&\s*C|IMP|SUB)\s*\)", " ", nm, flags=re.I)
        nm = re.sub(r"Avg\s*:.*$", " ", nm, flags=re.I)
        # Strip any dismissal / status text glued onto player name (e.g. "Shamyl Hussain c Nazar", "Sharoon Siraj batting", "Yasir Khan b Khan")
        nm = re.sub(r"\s+(?:batting|not\s+out|yet\s+to\s+bat|retired\s+hurt|hit\s+wicket|run\s+out).*$", "", nm, flags=re.I)
        nm = re.sub(r"\s+(?:c|b|lbw|st)\s+[A-Za-z].*$", "", nm, flags=re.I)
        nm = re.sub(r"\s+", " ", nm.replace("*", "")).strip(" -|•,:")
        return nm

    def _add_player(raw_nm, purl="", role="BATTER"):
        nm = _clean_crex_nm(raw_nm)
        u = nm.upper()
        if not is_valid_player_name(nm) or u in seen:
            return
        if re.search(r"\b(?:extras?|total|fall of wickets|did not bat|playing xi|innings|powerplay|yet to bat|bowler|batter|runs?)\b", nm, re.I):
            return
        is_c = bool(re.search(r"\(\s*C(?:\s*&\s*WK)?\s*\)", raw_nm or "", re.I))
        if purl and any(b in purl.lower() for b in ("flag", "team", "logo", "banner", "placeholder", "default", "dummy", "silhouette")):
            purl = ""
        if purl:
            photos[u] = purl
        seen.add(u)
        out.append({
            "name": nm,
            "role": normalize_role(role),
            "jersey": "—",
            "isCaptain": is_c,
            "isViceCaptain": False,
            "photoUrl": purl or photos.get(u, ""),
            "profileUrl": "",
            "stats": {},
        })

    # 1. Existing class-based card extraction first
    base_cards, photos = _extract_xi_cards_from_html(html_text, photos)
    for bc in base_cards:
        _add_player(bc.get("name", ""), bc.get("photoUrl", ""), bc.get("role", "BATTER"))

    # 2. Extract batting table rows ONLY (skip BOWLING tables so opposing bowlers never mix into batting team XI)
    for tbl in soup.select("table"):
        hdr_txt = " ".join(th.get_text(" ", strip=True) for th in tbl.select("thead th, tr:first-child th, tr:first-child td")).upper()
        if any(k in hdr_txt for k in ("BOWLER", "ECON", "OVERS", "MAIDEN")) or (re.search(r"\bO\b", hdr_txt) and re.search(r"\bM\b", hdr_txt) and re.search(r"\bW\b", hdr_txt)):
            continue
        for row in tbl.select("tr"):
            cells = row.find_all(["td", "div"], recursive=False) or row.find_all("td")
            if len(cells) < 2:
                continue
            first_txt = cells[0].get_text(" ", strip=True)
            if not first_txt or re.search(r"^(?:batter|batsman|extras?|total|fall of|did not bat|bowler|yet to bat)\b", first_txt, re.I):
                continue
            nm_el = cells[0].select_one(".player-name, .name, a") or cells[0].select_one("span") or cells[0]
            raw_nm = (nm_el.get_text("\n", strip=True) or "").split("\n")[0].strip()
            img_el = row.select_one("img")
            purl = abs_img_url((img_el.get("src") or img_el.get("data-src") or img_el.get("ng-src") or img_el.get("data-lazy-src")) if img_el else "")
            if len(raw_nm.split()) <= 4 and re.search(r"[A-Za-z]{2,}", raw_nm):
                _add_player(raw_nm, purl, "BATTER")

    for row in soup.select(".batting-row, .batter-row"):
        cells = row.find_all(["td", "div"], recursive=False) or row.find_all("td")
        if len(cells) < 2:
            continue
        first_txt = cells[0].get_text(" ", strip=True)
        # Skip header/total/extras lines
        if not first_txt or re.search(r"^(?:batter|batsman|extras?|total|fall of|did not bat|bowler|yet to bat)\b", first_txt, re.I):
            continue
        nm_el = cells[0].select_one(".player-name, .name, a") or cells[0].select_one("span") or cells[0]
        raw_nm = (nm_el.get_text("\n", strip=True) or "").split("\n")[0].strip()
        img_el = row.select_one("img")
        purl = abs_img_url((img_el.get("src") or img_el.get("data-src") or img_el.get("ng-src") or img_el.get("data-lazy-src")) if img_el else "")
        if len(raw_nm.split()) <= 4 and re.search(r"[A-Za-z]{2,}", raw_nm):
            _add_player(raw_nm, purl, "BATTER")

    # 3. Scan cards under 'PLAYING XI' or 'DID NOT BAT' headings (matches CREX Scorecard 2-col avatar + name + Avg: layout)
    for hdr in soup.find_all(["h1", "h2", "h3", "h4", "div", "span", "p"]):
        htxt = (hdr.get_text(" ", strip=True) or "").upper()
        if htxt not in ("PLAYING XI", "DID NOT BAT", "YET TO BAT"):
            continue
        container = hdr.parent
        for _ in range(3):
            if not container:
                break
            cards = container.find_all(["a", "div"], recursive=True)
            found_here = 0
            for c in cards:
                # Look for compact leaf-ish card containing an <img> and player name + 'Avg:'
                imgs = c.find_all("img")
                if len(imgs) != 1:
                    continue
                ctxt = c.get_text(" | ", strip=True)
                if len(ctxt) > 120 or len(ctxt) < 3:
                    continue
                # Domestic CREX matches (e.g., KRL vs PTV) show avatar + name WITHOUT "Avg:"
                if re.search(r"\b(?:PLAYING XI|DID NOT BAT|YET TO BAT|INNINGS HAS NOT|MATCH INFO|POINTS TABLE|SCORECARD|COMMENTARY|GET APP)\b", ctxt, re.I):
                    continue
                parts = [p.strip() for p in ctxt.split("|") if p.strip() and "AVG:" not in p.upper()]
                if not parts:
                    continue
                img_el = imgs[0]
                purl = abs_img_url(img_el.get("src") or img_el.get("data-src") or img_el.get("ng-src") or img_el.get("data-lazy-src"))
                _add_player(parts[0], purl, "BATTER")
                found_here += 1
            if found_here >= 2:
                break
            container = container.parent

    return _strip_dup_and_staff(out)[:11], photos


def fetch_full_playing_xi_from_crex(browser, url):
    """Top-grade CREX Playing XI scraper: goes straight to CREX /scorecard (and clicks tabs if needed), grabs all 11+11 players & cricketvectors photos."""
    xi1, xi2, photos = [], [], {}
    info_page = None
    sc_clicked = False
    XI_DEBUG.update({
        "status": "running",
        "url": url,
        "sc_clicked": False,
        "error": "",
        "updated_at": datetime.now().strftime("%H:%M:%S"),
    })
    try:
        info_page = browser.new_page(viewport={"width": 1280, "height": 900})
        # Try direct /scorecard URL first (CREX supports .../match-updates-XXXX/scorecard)
        base_u = url.split("?")[0].rstrip("/")
        for suffix in ("/scorecard", ""):
            if suffix and base_u.endswith(suffix):
                continue
            target_u = base_u + suffix
            try:
                info_page.goto(target_u, wait_until="domcontentloaded", timeout=25000)
                time.sleep(2.2)
                if suffix == "/scorecard" and ("scorecard" in (info_page.url or "").lower()):
                    sc_clicked = True
                    break
            except Exception:
                continue

        # Fallback: click Scorecard tab if not already on scorecard URL
        if not sc_clicked:
            for sel in (
                "a:has-text('Scorecard')", "button:has-text('Scorecard')",
                "div[role='tab']:has-text('Scorecard')", "span:has-text('Scorecard')",
                "li:has-text('Scorecard')",
            ):
                loc = info_page.locator(sel).first
                if loc.count() > 0:
                    try:
                        loc.click(timeout=2500)
                        sc_clicked = True
                        time.sleep(2.0)
                        break
                    except Exception:
                        pass

        if sc_clicked:
            for y in (500, 1200, 1800, 0):
                try:
                    info_page.evaluate(f"window.scrollTo(0, {y})")
                    time.sleep(0.35)
                except Exception:
                    pass
            time.sleep(0.6)
            def _grab_js_avatar_players():
                """Direct live-DOM extractor: grabs every visible player avatar <img> paired with its nearest name text."""
                try:
                    return info_page.evaluate("""() => {
                        const badUrl = /flag|team[-_]?logo|logo|banner|placeholder|default|dummy|silhouette|icon|svg|badge|sprite|get[-_]?app|arrow/i;
                        const badTxt = /^(?:extras?|total|fall of wickets?|did not bat|playing xi|yet to bat|innings|powerplay|match info|live|scorecard|points table|discussions?|commentary|news|overs?|get app|toss|crr|rrr|target|pp|p1|p2|p3|won|opt|bat|bowl|batter|bowler|runs?)$/i;
                        const seen = new Set();
                        const res = [];
                        const imgs = Array.from(document.querySelectorAll('img'));
                        for (const img of imgs) {
                            const rect = img.getBoundingClientRect();
                            if (rect.width < 24 || rect.height < 24 || rect.width > 160 || img.offsetParent === null) continue;
                            const src = (img.currentSrc || img.src || img.getAttribute('data-src') || img.getAttribute('ng-src') || '').trim();
                            if (!src || badUrl.test(src) || src.startsWith('data:image/svg')) continue;
                            let card = img.parentElement;
                            let name = '';
                            for (let lvl = 0; lvl < 3 && card; lvl++) {
                                const raw = (card.innerText || '').trim();
                                const lines = raw.split(/\n+/).map(s => s.trim()).filter(Boolean)
                                    .filter(s => !/^avg\s*:/i.test(s) && !/^\d+[\s\-\/.]*\d*$/.test(s) && !badTxt.test(s));
                                if (lines.length >= 1 && lines[0].length >= 3 && lines[0].length <= 32) {
                                    const cand = lines[0].replace(/\(\s*(?:C|VC|WK|C\s*&\s*WK|WK\s*&\s*C|IMP|SUB)\s*\)/gi, '').replace(/\s+(?:batting|not\s+out|yet\s+to\s+bat|retired.*|hit\s+wicket.*|run\s+out.*|(?:c|b|lbw|st)\s+[A-Za-z].*)$/i, '').replace(/\*/g, '').trim();
                                    const words = cand.split(/\s+/);
                                    if (words.length >= 1 && words.length <= 4 && /[A-Za-z]{2,}/.test(cand) && !/\d{2,}/.test(cand) && !badTxt.test(cand)) {
                                        name = cand;
                                        break;
                                    }
                                }
                                card = card.parentElement;
                            }
                            if (!name) continue;
                            const key = name.toUpperCase();
                            if (seen.has(key)) continue;
                            seen.add(key);
                            res.push({ name, photoUrl: src });
                        }
                        return res;
                    }""") or []
                except Exception:
                    return []

            def _scroll_and_grab_sc(_photos):
                try:
                    _max_h = info_page.evaluate("document.body.scrollHeight || 2800") or 2800
                except Exception:
                    _max_h = 2800
                for _y in (400, 900, 1500, 2200, int(_max_h), 0):
                    try:
                        info_page.evaluate(f"window.scrollTo(0, {_y})")
                        time.sleep(0.32)
                    except Exception:
                        pass
                time.sleep(0.45)
                html_xi, _photos = _extract_crex_scorecard_xi_from_html(info_page.content(), _photos)
                js_items = _grab_js_avatar_players()
                merged = list(html_xi)
                for it in js_items:
                    nm = (it.get("name") or "").strip()
                    pu = abs_img_url(it.get("photoUrl") or "")
                    if not nm or not is_valid_player_name(nm):
                        continue
                    if pu and any(b in pu.lower() for b in ("flag", "team", "logo", "banner", "placeholder", "default", "dummy", "silhouette")):
                        pu = ""
                    if pu:
                        _photos[nm.upper()] = pu
                    merged.append({
                        "name": nm,
                        "role": "BATTER",
                        "jersey": "—",
                        "isCaptain": False,
                        "isViceCaptain": False,
                        "photoUrl": pu,
                        "profileUrl": "",
                        "stats": {},
                    })
                return _strip_dup_and_staff(merged), _photos

            # Explicitly click BOTH Team 1 & Team 2 Scorecard tabs so neither team is skipped or swapped
            t1_abbr = (LATEST_DATA.get("team1", {}).get("abbr") or "").strip().upper()
            t2_abbr = (LATEST_DATA.get("team2", {}).get("abbr") or "").strip().upper()
            sc_tabs = info_page.locator("button, .team-tab, .inning-tab, .scorecard-tabs button, .scorecard-tabs div, [class*='team-tab'], [class*='inning'], [role='tab']")
            _skip_nav = ("MATCH INFO", "LIVE", "SCORECARD", "DISCUSSION", "COMMENTARY", "POINTS TABLE", "GET APP", "NEWS", "OVER")
            _t1_btn, _t2_btn = None, None
            for idx in range(sc_tabs.count()):
                btn = sc_tabs.nth(idx)
                try:
                    btxt = (btn.inner_text(timeout=500) or "").strip().upper()
                    if not btxt or len(btxt) > 40 or any(s in btxt for s in _skip_nav):
                        continue
                    if t1_abbr and len(t1_abbr) >= 2 and re.search(rf"\b{re.escape(t1_abbr)}\b", btxt) and _t1_btn is None:
                        _t1_btn = btn
                    elif t2_abbr and len(t2_abbr) >= 2 and re.search(rf"\b{re.escape(t2_abbr)}\b", btxt) and _t2_btn is None:
                        _t2_btn = btn
                except Exception:
                    continue

            try:
                _dbg_tabs = []
                for _i in range(min(sc_tabs.count(), 25)):
                    _bt = (sc_tabs.nth(_i).inner_text(timeout=300) or "").strip()
                    if _bt and len(_bt) <= 35:
                        _dbg_tabs.append(_bt)
                XI_DEBUG["tabs_found"] = _dbg_tabs[:12]
            except Exception:
                pass
            # Positional fallback if team abbr didn't match tab text directly (e.g. "PTV 306-10 (50.0)" / "KRL")
            if _t1_btn is None or _t2_btn is None:
                _cand_tabs = []
                for idx in range(sc_tabs.count()):
                    btn = sc_tabs.nth(idx)
                    try:
                        btxt = (btn.inner_text(timeout=400) or "").strip()
                        bu = btxt.upper()
                        if not btxt or len(btxt) > 40 or any(s in bu for s in _skip_nav):
                            continue
                        if re.fullmatch(r"[\d\s\-/.()]+", btxt):
                            continue
                        _cand_tabs.append(btn)
                    except Exception:
                        continue
                if _t1_btn is None and len(_cand_tabs) >= 1:
                    _t1_btn = _cand_tabs[0]
                if _t2_btn is None and len(_cand_tabs) >= 2:
                    _t2_btn = _cand_tabs[1] if _cand_tabs[1] != _t1_btn else (_cand_tabs[0] if len(_cand_tabs) >= 2 else None)

            def _tab_team_code(btn_el):
                if btn_el is None:
                    return ""
                try:
                    raw = (btn_el.inner_text(timeout=400) or "").strip().upper()
                    m = re.match(r"^([A-Z][A-Z0-9\-]{1,10})", raw)
                    return m.group(1) if m else ""
                except Exception:
                    return ""

            _tab1_code = _tab_team_code(_t1_btn)
            _tab2_code = _tab_team_code(_t2_btn)

            if _t1_btn is not None:
                try:
                    _t1_btn.click(timeout=2500)
                    time.sleep(1.4)
                except Exception:
                    pass
            sc_xi1, photos = _scroll_and_grab_sc(photos)
            if len(sc_xi1) >= 1:
                xi1 = sc_xi1[:11]

            _t1_exact_sigs = {((p.get("name") or "").upper().strip(), (p.get("photoUrl") or "").strip()) for p in xi1}

            if _t2_btn is not None:
                try:
                    _t2_btn.click(timeout=2500)
                    time.sleep(1.5)
                except Exception:
                    pass
                sc_xi2, photos = _scroll_and_grab_sc(photos)
                # Prevent exact Team 1 players (e.g. from persistent header) leaking into Team 2
                filtered_xi2 = []
                for p in sc_xi2:
                    sig = ((p.get("name") or "").upper().strip(), (p.get("photoUrl") or "").strip())
                    if sig in _t1_exact_sigs and sig[1]:
                        continue
                    filtered_xi2.append(p)
                if len(filtered_xi2) >= 1:
                    xi2 = filtered_xi2[:11]
                elif len(sc_xi2) >= 1:
                    xi2 = sc_xi2[:11]

            # Align xi1/xi2 strictly to LATEST_DATA team1/team2 order (never swap!)
            _cur_t1 = (LATEST_DATA.get("team1", {}).get("abbr") or "").strip().upper()
            _cur_t2 = (LATEST_DATA.get("team2", {}).get("abbr") or "").strip().upper()
            if _tab1_code and _tab2_code and _cur_t1 and _cur_t2:
                if (_tab1_code == _cur_t2 and _tab2_code == _cur_t1) or (
                    _tab1_code == _cur_t2 and _tab2_code != _cur_t2
                ):
                    xi1, xi2 = xi2, xi1

        # Strictly Scorecard-only: do not fall back to Match info / Live / Squad tabs
        if xi2 and xi1 and len(xi1) == len(xi2) and [p.get('name','').upper() for p in xi2] == [p.get('name','').upper() for p in xi1]:
            xi2 = []

        # 5. Strip duplicate placeholder photo URLs shared by >= 2 players
        url_counts = {}
        for _p in (xi1 + xi2):
            _u = (_p.get("photoUrl") or "").strip()
            if _u:
                url_counts[_u] = url_counts.get(_u, 0) + 1
        for _p in (xi1 + xi2):
            _u = (_p.get("photoUrl") or "").strip()
            if _u and url_counts.get(_u, 0) >= 2:
                _p["photoUrl"] = ""
        photos = {k: v for k, v in photos.items() if v and url_counts.get(v, 0) < 2}
        for _p in (xi1 + xi2):
            if _p.get("photoUrl"):
                photos[_p["name"].upper()] = _p["photoUrl"]

        XI_DEBUG.update({
            "status": "ok",
            "url": url,
            "page_url": info_page.url if info_page else "",
            "sc_clicked": bool(locals().get("sc_clicked", False)),
            "t1_abbr": (LATEST_DATA.get("team1", {}).get("abbr") or ""),
            "t2_abbr": (LATEST_DATA.get("team2", {}).get("abbr") or ""),
            "xi1_count": len(xi1),
            "xi2_count": len(xi2),
            "photos_count": len(photos),
            "error": "",
            "updated_at": datetime.now().strftime("%H:%M:%S"),
        })
        print(f"[INFO] CREX Scorecard XI cached ONCE (locked): Team1={len(xi1)}, Team2={len(xi2)}, Photos={len(photos)}")
    except Exception as exc:
        XI_DEBUG.update({
            "status": "error",
            "url": url,
            "error": str(exc),
            "xi1_count": len(xi1),
            "xi2_count": len(xi2),
            "updated_at": datetime.now().strftime("%H:%M:%S"),
        })
        print(f"[WARN] Full XI fetch skipped: {exc}")
    finally:
        if info_page:
            try:
                info_page.close()
            except Exception:
                pass
    _save_t1 = (LATEST_DATA.get("team1", {}).get("abbr") or "T1").strip().upper()
    _save_t2 = (LATEST_DATA.get("team2", {}).get("abbr") or "T2").strip().upper()
    FULL_XI_CACHE["url"] = url
    FULL_XI_CACHE["t1_abbr"] = _save_t1
    FULL_XI_CACHE["t2_abbr"] = _save_t2
    FULL_XI_CACHE["xi1"] = xi1[:11]
    FULL_XI_CACHE["xi2"] = xi2[:11]
    FULL_XI_CACHE["photos"] = photos
    FULL_XI_CACHE["locked"] = True
    if xi1 or xi2:
        t1_k = LATEST_DATA["team1"].get("abbr") or "T1"
        t2_k = LATEST_DATA["team2"].get("abbr") or "T2"
        LATEST_DATA["xi"] = {t1_k: xi1, t2_k: xi2}
        if photos:
            merged = dict(LATEST_DATA.get("playerPhotos") or {})
            merged.update(photos)
            LATEST_DATA["playerPhotos"] = merged



def _compute_last_wkt_and_next_bat(parsed):
    """Auto-compute clean, real-time LAST WICKET & NEXT BATSMAN from active scorecard + Playing XI."""
    inns_num = int(parsed.get("innings") or 1)
    active_wkts = int((parsed.get("team2") if inns_num == 2 else parsed.get("team1") or {}).get("wickets") or 0)
    sc_inns = parsed.get("scorecardInnings") or []
    if sc_inns:
        active_inn = sc_inns[-1]
        active_bat_rows = active_inn.get("battingRows") or []
        active_ytb = list(active_inn.get("yetToBat") or [])
    else:
        active_bat_rows = parsed.get("battingRows") or []
        active_ytb = list(parsed.get("yetToBat") or [])

    # Build normalized set of batters already batting or dismissed
    used_names = set()
    for slot in ("bat1", "bat2"):
        nm = str((parsed.get(slot) or {}).get("name") or "").replace("*", "").strip().upper()
        if is_valid_player_name(nm) and nm not in ("BATSMAN 1", "BATSMAN 2"):
            used_names.add(nm)
    dismissed_valid = []
    for rw in active_bat_rows:
        if not rw:
            continue
        nm_clean = re.sub(r"\(.*?\)", "", str(rw[0] or "")).replace("*", "").strip().upper()
        if not is_valid_player_name(nm_clean):
            continue
        used_names.add(nm_clean)
        is_no = bool(rw[4]) if len(rw) > 4 else False
        if not is_no:
            dismissed_valid.append((nm_clean, rw))

    def _already_used(cand_u):
        if cand_u in used_names:
            return True
        for ex in used_names:
            if _is_same_player_name(cand_u, ex):
                return True
        return False

    # LAST WICKET: strictly real player name only; "--" when 0 wickets have fallen
    cur_lw = str(parsed.get("lastWkt") or "").strip().upper()
    if dismissed_valid:
        nm_lo, rw_lo = dismissed_valid[-1]
        r_lo = str(rw_lo[3] or "").strip() if len(rw_lo) > 3 else ""
        b_lo = str(rw_lo[5] or "").strip() if len(rw_lo) > 5 else ""
        sc_lo = f"{r_lo}({b_lo})" if (b_lo and b_lo != "--" and "(" not in r_lo) else r_lo
        parsed["lastWkt"] = f"{nm_lo} {sc_lo}".strip()[:36]
    elif active_wkts == 0:
        parsed["lastWkt"] = "--"
    elif not cur_lw or cur_lw == "--" or not re.search(r"[A-Z]{2,}", cur_lw):
        parsed["lastWkt"] = "--"

    # NEXT BATSMAN: prefer Cricbuzz exact batting-order yetToBat, else active Playing XI
    next_cand = ""
    if active_wkts >= 10:
        next_cand = "ALL OUT"
    else:
        for nm in active_ytb:
            cu = re.sub(r"\(.*?\)", "", str(nm or "")).replace("*", "").strip().upper()
            if is_valid_player_name(cu) and not _already_used(cu):
                next_cand = cu[:30]
                break
        if not next_cand:
            xi_map = parsed.get("xi") or {}
            t_key = (parsed.get("team2") if inns_num == 2 else parsed.get("team1") or {}).get("abbr") or ""
            bat_xi = xi_map.get(t_key) or (list(xi_map.values())[0] if xi_map else [])
            for p in bat_xi:
                cu = re.sub(r"\(.*?\)", "", str((p or {}).get("name") or "")).replace("*", "").strip().upper()
                if is_valid_player_name(cu) and not _already_used(cu):
                    next_cand = cu[:30]
                    break
    if next_cand:
        parsed["nextBat"] = next_cand
    else:
        cur_nb = str(parsed.get("nextBat") or "").strip().upper()
        if not cur_nb or not is_valid_player_name(cur_nb) or _already_used(cur_nb):
            parsed["nextBat"] = "--"


def scraper_loop():
    if not PLAYWRIGHT_OK:
        print("[WARN] Playwright not installed. Run: pip install playwright && playwright install chromium")
        return
    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        page = browser.new_page(viewport={"width": 1280, "height": 900})
        loaded_url = None
        need_xi_url = None
        xi_retry_count = 0
        xi_next_retry_at = 0.0
        while True:
            url = CONFIG["crex_url"]
            if "REPLACE_WITH_YOUR_MATCH_URL" in url:
                time.sleep(0.4)
                continue
            try:
                if loaded_url != url:
                    print(f"[INFO] Loading {url}")
                    page.goto(url, wait_until="domcontentloaded", timeout=30000)
                    loaded_url = url
                    need_xi_url = url
                    xi_retry_count = 0
                    xi_next_retry_at = 0.0
                    time.sleep(1.0)
                    # Publish live score IMMEDIATELY before Playing XI scrape
                    try:
                        _fast_html = page.content()
                        _fast_parsed = parse_crex_html(_fast_html, url)
                        LATEST_DATA.update(_fast_parsed)
                    except Exception as _fe:
                        print(f"[WARN] Fast initial parse skipped: {_fe}")
                if (XI_DEBUG.get("status") == "queued" or need_xi_url == url) and not (FULL_XI_CACHE.get("url") == url and FULL_XI_CACHE.get("locked")):
                    # Fetch Playing XI (22 players + photos) ONCE from CREX Scorecard page only
                    if need_xi_url == url:
                        need_xi_url = None
                    try:
                        fetch_full_playing_xi_from_crex(browser, url)
                    except Exception as _xe:
                        FULL_XI_CACHE["url"] = url
                        FULL_XI_CACHE["locked"] = True
                        XI_DEBUG.update({"status": "loop_error", "error": str(_xe), "updated_at": datetime.now().strftime("%H:%M:%S")})
                        print(f"[WARN] Full Playing XI failed: {_xe}")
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
                    cb_rows = list(CRICBUZZ_XI_CACHE["battingRows"])
                    parsed["battingRows"] = cb_rows
                    parsed["extrasText"] = CRICBUZZ_XI_CACHE.get("extrasText", "")
                    parsed["totalText"] = CRICBUZZ_XI_CACHE.get("totalText", "")
                    parsed["yetToBat"] = list(CRICBUZZ_XI_CACHE.get("yetToBat") or [])
                    # Sync exact 4s & 6s from scorecard rows onto live bottom bar bat1/bat2
                    for _slot in ("bat1", "bat2"):
                        _bp = parsed.get(_slot)
                        if not _bp or not _bp.get("name"):
                            continue
                        _bn = re.sub(r"\(.*?\)", "", str(_bp["name"])).replace("*", "").strip().upper()
                        _last = _bn.split()[-1] if _bn.split() else ""
                        for _rw in cb_rows:
                            if len(_rw) < 8:
                                continue
                            _rn = re.sub(r"\(.*?\)", "", str(_rw[0] or "")).replace("*", "").strip().upper()
                            if _rn and (_rn == _bn or _bn in _rn or _rn in _bn or (len(_last) >= 4 and _last in _rn)):
                                _f4s, _s6s = str(_rw[6]).strip(), str(_rw[7]).strip()
                                if _f4s.isdigit():
                                    _bp["fours"] = int(_f4s)
                                if _s6s.isdigit():
                                    _bp["sixes"] = int(_s6s)
                                if len(_rw) >= 9 and str(_rw[8]).strip() not in ("", "--"):
                                    _bp["sr"] = str(_rw[8]).strip()
                                break
                if CRICBUZZ_XI_CACHE.get("bowlingRows"):
                    parsed["bowlingRows"] = list(CRICBUZZ_XI_CACHE["bowlingRows"])
                if CRICBUZZ_XI_CACHE.get("scorecardInnings"):
                    parsed["scorecardInnings"] = list(CRICBUZZ_XI_CACHE["scorecardInnings"])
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
                    if parsed["team1"].get("abbr") in ("", "TA", "TM") and CRICBUZZ_XI_CACHE.get("t1_abbr"):
                        parsed["team1"]["abbr"] = CRICBUZZ_XI_CACHE["t1_abbr"]
                        parsed["team1"]["name"] = CRICBUZZ_XI_CACHE.get("t1_name") or CRICBUZZ_XI_CACHE["t1_abbr"]
                        parsed["team1"]["short"] = parsed["team1"]["name"][:12]
                    if parsed["team2"].get("abbr") in ("", "TB", "TM") and CRICBUZZ_XI_CACHE.get("t2_abbr"):
                        parsed["team2"]["abbr"] = CRICBUZZ_XI_CACHE["t2_abbr"]
                        parsed["team2"]["name"] = CRICBUZZ_XI_CACHE.get("t2_name") or CRICBUZZ_XI_CACHE["t2_abbr"]
                        parsed["team2"]["short"] = parsed["team2"]["name"][:12]
                    t1_ck = parsed["team1"].get("abbr") or "T1"
                    t2_ck = parsed["team2"].get("abbr") or "T2"
                    parsed["xi"] = {
                        t1_ck: list(CRICBUZZ_XI_CACHE.get("xi1") or []),
                        t2_ck: list(CRICBUZZ_XI_CACHE.get("xi2") or []),
                    }
                elif FULL_XI_CACHE.get("url") == url and (FULL_XI_CACHE.get("xi1") or FULL_XI_CACHE.get("xi2")):
                    # Strictly serve the one-time cached Scorecard Playing XI (no live-page mixing)
                    if FULL_XI_CACHE.get("photos"):
                        merged_p = dict(FULL_XI_CACHE["photos"])
                        merged_p.update(parsed.get("playerPhotos") or {})
                        parsed["playerPhotos"] = merged_p
                    t1_k = (parsed["team1"].get("abbr") or "T1").strip().upper()
                    t2_k = (parsed["team2"].get("abbr") or "T2").strip().upper()
                    c_t1 = (FULL_XI_CACHE.get("t1_abbr") or "").strip().upper()
                    c_t2 = (FULL_XI_CACHE.get("t2_abbr") or "").strip().upper()
                    if c_t1 and c_t2 and t1_k == c_t2 and t2_k == c_t1:
                        parsed["xi"] = {
                            t1_k: list(FULL_XI_CACHE.get("xi2") or []),
                            t2_k: list(FULL_XI_CACHE.get("xi1") or []),
                        }
                    else:
                        parsed["xi"] = {
                            t1_k: list(FULL_XI_CACHE.get("xi1") or []),
                            t2_k: list(FULL_XI_CACHE.get("xi2") or []),
                        }
                try:
                    _compute_last_wkt_and_next_bat(parsed)
                except Exception:
                    pass
                LATEST_DATA.update(parsed)
            except Exception as exc:
                print(f"[ERR] Scrape failed: {exc}")
            time.sleep(CONFIG["poll_seconds"])


@app.route("/")
def serve_overlay():
    return send_from_directory(".", "index.html")



@app.route("/api/img-proxy")
def img_proxy():
    """Proxy player images (especially Cricbuzz CDN) with proper Referer and size fallbacks."""
    if not REQUESTS_OK:
        return ("", 404)
    raw_url = (request.args.get("url") or "").strip()
    if not raw_url or not raw_url.startswith(("http://", "https://")):
        return ("", 400)
    # Restrict proxy strictly to trusted cricket image hosts
    host = (urlparse(raw_url).hostname or "").lower()
    allowed_hosts = ("cricbuzz.com", "crex.live", "cricketvectors.akamaized.net", "akamaized.net", "cricapi.com")
    if not any(host == h or host.endswith("." + h) for h in allowed_hosts):
        return ("", 403)

    now = time.time()
    cached = IMG_PROXY_CACHE.get(raw_url)
    if cached and (now - cached[2] < 86400):
        resp = Response(cached[0], mimetype=cached[1])
        resp.headers["Cache-Control"] = "public, max-age=86400"
        return resp

    candidates = [raw_url]
    # If this is a Cricbuzz static image ID, try multiple CDN URL formats/sizes
    m_cb = re.search(r"/i1/c(\d+)/", raw_url)
    if m_cb and "cricbuzz.com" in host:
        fid = m_cb.group(1)
        for cand in (
            f"https://static.cricbuzz.com/a/img/v1/152x152/i1/c{fid}/player.jpg",
            f"https://static.cricbuzz.com/a/img/v1/192x192/i1/c{fid}/player.jpg",
            f"https://static.cricbuzz.com/a/img/v1/i1/c{fid}/i.jpg",
            f"https://static.cricbuzz.com/a/img/v1/72x72/i1/c{fid}/player.jpg",
        ):
            if cand not in candidates:
                candidates.append(cand)

    hdrs = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
        "Accept": "image/avif,image/webp,image/apng,image/*,*/*;q=0.8",
        "Referer": "https://www.cricbuzz.com/" if "cricbuzz" in host else "https://crex.live/",
    }
    for cand_url in candidates:
        try:
            r = requests.get(cand_url, headers=hdrs, timeout=8)
            ct = (r.headers.get("Content-Type") or "").split(";")[0].strip().lower()
            if r.status_code == 200 and r.content and ct.startswith("image/") and "svg" not in ct:
                # Cache up to 300 images in memory
                if len(IMG_PROXY_CACHE) > 300:
                    oldest = min(IMG_PROXY_CACHE.items(), key=lambda kv: kv[1][2])[0]
                    IMG_PROXY_CACHE.pop(oldest, None)
                IMG_PROXY_CACHE[raw_url] = (r.content, ct, now)
                resp = Response(r.content, mimetype=ct)
                resp.headers["Cache-Control"] = "public, max-age=86400"
                return resp
        except Exception:
            continue
    return ("", 404)


@app.route("/api/score")
def get_score():
    return jsonify(LATEST_DATA)


@app.route("/api/xi-debug")
def get_xi_debug():
    out = dict(XI_DEBUG)
    out["config_url"] = CONFIG.get("crex_url", "")
    out["full_xi_cache_counts"] = {
        "xi1": len(FULL_XI_CACHE.get("xi1") or []),
        "xi2": len(FULL_XI_CACHE.get("xi2") or []),
        "photos": len(FULL_XI_CACHE.get("photos") or {}),
    }
    return jsonify(out)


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
        r"cricbuzz\.com/(?:live-cricket-scores|cricket-scores|live-cricket-scorecard|cricket-match-facts|cricket-match-squads|cricket-commentary|cricket-full-commentary|cricket-match-highlights|cricket-match-news)/(\d+)(?:/([^?#]+))?",
        u,
        re.I,
    )
    if not m:
        m_any = re.search(r"cricbuzz\.com/[^?#]*/(\d{4,})(?:/([^?#]+))?", u, re.I)
        if not m_any:
            return u
        m = m_any
    slug = (m.group(2) or "match").strip("/")
    return f"https://www.cricbuzz.com/cricket-match-squads/{m.group(1)}/{slug}"


def _extract_cricbuzz_team_meta(html_text, soup=None):
    """Extract Team 1 & Team 2 display names and abbreviations from a Cricbuzz page."""
    t1_name, t1_abbr, t2_name, t2_abbr = "", "", "", ""
    if soup is not None:
        cands = []
        if soup.title and soup.title.string:
            cands.append(soup.title.string)
        og = soup.select_one('meta[property="og:title"]')
        if og and og.get("content"):
            cands.append(og.get("content"))
        for h in soup.select("h1, h2"):
            cands.append(h.get_text(" ", strip=True))
        for cand in cands:
            m = re.search(
                r"([A-Za-z][A-Za-z0-9\s\-&]{1,28}?)\s+vs?\s+([A-Za-z][A-Za-z0-9\s\-&]{1,28}?)(?:\s*[,|\-•]|\s+Squads|\s+Playing|\s+Match|\s+LIVE|$)",
                cand,
                re.I,
            )
            if m:
                c1, c2 = clean_team_name(m.group(1)), clean_team_name(m.group(2))
                if c1 and c2 and c1 != c2:
                    t1_name, t2_name = c1, c2
                    t1_abbr, t2_abbr = make_abbr(c1), make_abbr(c2)
                    break
    # Try JSON teamName / teamSName pairs as override for exact short names
    unesc = html_text.replace('\\"', '"').replace('\\\\', '\\')
    m_hdr = re.search(
        r'"team1"\s*:\s*\{[^{}]*"teamName"\s*:\s*"([^"]+)"[^{}]*"teamSName"\s*:\s*"([^"]+)"',
        unesc,
    )
    m_hdr2 = re.search(
        r'"team2"\s*:\s*\{[^{}]*"teamName"\s*:\s*"([^"]+)"[^{}]*"teamSName"\s*:\s*"([^"]+)"',
        unesc,
    )
    if m_hdr:
        t1_name = clean_team_name(m_hdr.group(1)) or t1_name
        t1_abbr = clean_team_name(m_hdr.group(2))[:6] or t1_abbr
    if m_hdr2:
        t2_name = clean_team_name(m_hdr2.group(1)) or t2_name
        t2_abbr = clean_team_name(m_hdr2.group(2))[:6] or t2_abbr
    return t1_name, t1_abbr, t2_name, t2_abbr


def _extract_balanced_json_array(text, start_bracket_idx):
    depth = 0
    in_str = False
    esc = False
    for i in range(start_bracket_idx, min(len(text), start_bracket_idx + 80000)):
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    return text[start_bracket_idx:i + 1]
    return ""


def _parse_cricbuzz_json_xi(html_text):
    """Extract exact Team 1 & Team 2 Playing XI (11+11, no bench/coaches) from Cricbuzz Next.js JSON."""
    unesc = html_text.replace('\\"', '"').replace('\\\\', '\\')
    skip_ids = {"0", "182026", "170661", "170662", "182027"}
    staff_words = ("COACH", "PHYSIO", "TRAINER", "MANAGER", "ANALYST", "MENTOR", "DOCTOR", "MASSEUR", "DIRECTOR", "SELECTOR")

    team_blocks = []
    seen_team_sigs = set()
    for m in re.finditer(r'"(?:playing\s*XI|playingXi|playing_xi|playing\s*11)"\s*:\s*\[', unesc, re.I):
        arr_txt = _extract_balanced_json_array(unesc, m.end() - 1)
        if not arr_txt:
            continue
        before = unesc[max(0, m.start() - 1500):m.start()]
        tnm_list = list(re.finditer(r'"(?:teamName|name)"\s*:\s*"([^"]+)"', before))
        tsn_list = list(re.finditer(r'"(?:teamSName|shortName)"\s*:\s*"([^"]+)"', before))
        t_name = clean_team_name(tnm_list[-1].group(1)) if tnm_list else ""
        t_abbr = clean_team_name(tsn_list[-1].group(1))[:6] if tsn_list else (make_abbr(t_name) if t_name else "")
        t_label = (t_name + " " + t_abbr).strip().upper()

        raw_players = None
        try:
            parsed = json.loads(arr_txt)
            if isinstance(parsed, list):
                raw_players = parsed
        except Exception:
            raw_players = None

        players = []
        seen = set()
        if raw_players is not None:
            for item in raw_players:
                if not isinstance(item, dict):
                    continue
                nm = str(item.get("fullName") or item.get("name") or "").strip()
                if not nm or nm.upper() in seen or any(sw in nm.upper() for sw in staff_words):
                    continue
                role_txt = str(item.get("role") or item.get("playingRole") or "").strip()
                if any(sw in role_txt.upper() for sw in staff_words):
                    continue
                fid = ""
                for _fk in ("faceImageId", "imageId", "imgId"):
                    _fv = str(item.get(_fk) or "").strip()
                    if _fv and _fv.isdigit() and _fv not in skip_ids:
                        fid = _fv
                        break
                raw_purl = str(item.get("photoUrl") or item.get("imgUrl") or item.get("headshot") or "").strip()
                if raw_purl.startswith("//"):
                    raw_purl = "https:" + raw_purl
                purl = (
                    raw_purl if raw_purl.startswith("http")
                    else (f"https://static.cricbuzz.com/a/img/v1/192x192/i1/c{fid}/player.jpg" if fid else "")
                )
                pid_val = str(item.get("id") or "").strip()
                slug_nm = re.sub(r"[^a-z0-9]+", "-", nm.lower()).strip("-") or "player"
                prof_url = f"https://www.cricbuzz.com/profiles/{pid_val}/{slug_nm}" if pid_val.isdigit() else ""
                is_c = bool(item.get("captain"))
                is_k = bool(item.get("keeper"))
                seen.add(nm.upper())
                players.append({
                    "name": nm,
                    "role": normalize_role("WK" if is_k else role_txt),
                    "jersey": "—",
                    "isCaptain": is_c,
                    "isViceCaptain": False,
                    "photoUrl": purl,
                    "profileUrl": prof_url,
                    "stats": {},
                })
                if len(players) >= 11:
                    break
        else:
            for pm in re.finditer(r'\{[^{}]*"(?:fullName|name)"\s*:\s*"([^"]+)"[^{}]*\}', arr_txt):
                obj = pm.group(0)
                nm = pm.group(1).strip()
                if not nm or nm.upper() in seen or any(sw in nm.upper() for sw in staff_words):
                    continue
                rm = re.search(r'"role"\s*:\s*"([^"]*)"', obj)
                role_txt = rm.group(1).strip() if rm else ""
                if any(sw in role_txt.upper() for sw in staff_words):
                    continue
                fid_m = re.search(r'"(?:faceImageId|imageId|imgId)"\s*:\s*"?(\d+)"?', obj)
                fid = fid_m.group(1) if fid_m else ""
                purl = f"https://static.cricbuzz.com/a/img/v1/192x192/i1/c{fid}/player.jpg" if (fid and fid not in skip_ids) else ""
                pid_m = re.search(r'"id"\s*:\s*"?(\d+)"?', obj)
                slug_nm = re.sub(r"[^a-z0-9]+", "-", nm.lower()).strip("-") or "player"
                prof_url = f"https://www.cricbuzz.com/profiles/{pid_m.group(1)}/{slug_nm}" if pid_m else ""
                is_c = bool(re.search(r'"captain"\s*:\s*true', obj, re.I))
                is_k = bool(re.search(r'"keeper"\s*:\s*true', obj, re.I))
                seen.add(nm.upper())
                players.append({
                    "name": nm,
                    "role": normalize_role("WK" if is_k else role_txt),
                    "jersey": "—",
                    "isCaptain": is_c,
                    "isViceCaptain": False,
                    "photoUrl": purl,
                    "profileUrl": prof_url,
                    "stats": {},
                })
                if len(players) >= 11:
                    break

        if len(players) >= 5:
            sig = tuple(p["name"].upper() for p in players[:5])
            if sig not in seen_team_sigs:
                seen_team_sigs.add(sig)
                team_blocks.append((t_label, t_name, t_abbr, players[:11]))

    if len(team_blocks) < 2:
        return "", "", "", [], "", "", "", []

    return (
        team_blocks[0][0], team_blocks[0][1], team_blocks[0][2], team_blocks[0][3],
        team_blocks[1][0], team_blocks[1][1], team_blocks[1][2], team_blocks[1][3],
    )


def _fetch_cricbuzz_html_playwright(url):
    """Fallback JS-rendered fetch for Cricbuzz squads page when HTTP returns incomplete data."""
    if not PLAYWRIGHT_OK:
        return ""
    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            try:
                page = browser.new_page(viewport={"width": 1280, "height": 900})
                page.goto(url, wait_until="domcontentloaded", timeout=25000)
                time.sleep(2.0)
                return page.content()
            finally:
                browser.close()
    except Exception as exc:
        print(f"[WARN] Playwright Cricbuzz XI fallback failed: {exc}")
        return ""



def _extract_cricbuzz_img_src(img_el):
    """Extract real static.cricbuzz.com image URL from <img>, including Next.js /_next/image?url=... proxies."""
    if not img_el:
        return ""
    bad_tokens = (
        "placeholder", "default", "c182026", "c170661", "c170662", "c182027",
        "c170659", "c170660", "c244970", "blank", "no-image", "no-photo",
        "cb_logo", "cb-logo", "cricbuzz_logo", "cricbuzz-logo", "/logo", "logo.",
        "favicon", "og-image", "og_image", "share", "banner", "icon", "sprite",
        "1200x630", "600x315", "stadium", "static.cricbuzz.com/images/",
    )
    raw_cands = []
    for attr in ("src", "data-src", "data-lazy-src", "source", "data-original"):
        v = (img_el.get(attr) or "").strip()
        if v:
            raw_cands.append(v)
    srcset = (img_el.get("srcset") or "").strip()
    if srcset:
        parts = [p.strip().split()[0] for p in srcset.split(",") if p.strip()]
        raw_cands.extend(reversed(parts))

    for s in raw_cands:
        if "/_next/image" in s and "url=" in s:
            try:
                qs = parse_qs(urlparse(s).query)
                if qs.get("url"):
                    s = unquote(qs["url"][0]).strip()
            except Exception:
                pass
        if s.startswith("//"):
            s = "https:" + s
        if not s.startswith("http"):
            continue
        sl = s.lower()
        if s.startswith("data:image/svg") or ".svg" in sl:
            continue
        if any(bt in sl for bt in bad_tokens):
            continue
        s = re.sub(r"/v1/\d+x\d+/", "/v1/192x192/", s)
        return s
    return ""


def _build_cricbuzz_dom_photo_map(soup):
    """Harvest {PLAYER_NAME_UPPER: photo_url} and {PLAYER_NAME_UPPER: profile_url} from Cricbuzz HTML DOM."""
    photo_map = {}
    url_map = {}
    for a in soup.select("a[href*='/profiles/']"):
        href = (a.get("href") or "").strip()
        if href.startswith("/"):
            href = "https://www.cricbuzz.com" + href
        nm_el = a.select_one(".cb-font-16, .cb-font-14, .font-medium, div:first-child")
        raw_nm = nm_el.get_text(" ", strip=True) if nm_el else a.get_text(" ", strip=True)
        clean_nm = re.sub(r"\(\s*(?:C|VC|WK|RP|SUB)\s*\)", " ", raw_nm, flags=re.I)
        clean_nm = re.sub(
            r"\b(?:batting\s+|bowling\s+)?(?:all[-\s]?rounder|wk[-\s]?batter|wicket[-\s]?keeper|bat(?:ter|sman)|bowler|captain|vice[-\s]?captain)\b",
            " ", clean_nm, flags=re.I
        )
        clean_nm = re.sub(r"\s+", " ", clean_nm).strip(" -|•,")
        u = clean_nm.upper()
        if not u or len(u) < 3 or len(u) > 40:
            continue
        if href.startswith("http") and u not in url_map:
            url_map[u] = href
        img = a.select_one("img")
        purl = _extract_cricbuzz_img_src(img)
        if purl and u not in photo_map:
            photo_map[u] = purl
    for img in soup.select("img[alt]"):
        alt_u = re.sub(r"\(\s*(?:C|VC|WK)\s*\)", "", (img.get("alt") or ""), flags=re.I).strip().upper()
        if len(alt_u) >= 3 and alt_u not in photo_map:
            purl = _extract_cricbuzz_img_src(img)
            if purl and "static.cricbuzz.com" in purl.lower():
                photo_map[alt_u] = purl
    return photo_map, url_map


def _fetch_cricbuzz_profile_photo(profile_url):
    """Fetch a single Cricbuzz player profile page and extract their real faceImageId photo URL."""
    if not REQUESTS_OK or not profile_url or "cricbuzz.com/profiles/" not in profile_url:
        return ""
    if profile_url in CB_PROFILE_PHOTO_CACHE:
        return CB_PROFILE_PHOTO_CACHE[profile_url]
    hdrs = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Referer": "https://www.cricbuzz.com/",
    }
    skip_ids = {"0", "182026", "170661", "170662", "182027", "170659", "170660", "244970"}
    found = ""
    try:
        r = requests.get(profile_url, headers=hdrs, timeout=8)
        if r.status_code == 200:
            html_t = r.text
            unesc = html_t.replace('\\"', '"').replace('\\\\', '\\')
            m_fid = re.search(r'"(?:faceImageId|imageId)"\s*:\s*"?(\d{4,})"?', unesc)
            if m_fid and m_fid.group(1) not in skip_ids:
                found = f"https://static.cricbuzz.com/a/img/v1/192x192/i1/c{m_fid.group(1)}/player.jpg"
            if not found:
                sp = BeautifulSoup(html_t, "html.parser")
                for img in sp.select("img"):
                    u = _extract_cricbuzz_img_src(img)
                    if u and "/i1/c" in u.lower():
                        found = u
                        break
    except Exception:
        found = ""
    CB_PROFILE_PHOTO_CACHE[profile_url] = found
    return found


def _backfill_cb_photos_bg(expected_url):
    """Background worker to fetch missing Cricbuzz player photos from each player's profile page."""
    try:
        all_p = list(CRICBUZZ_XI_CACHE.get("xi1") or []) + list(CRICBUZZ_XI_CACHE.get("xi2") or [])
        changed = False
        photos = dict(CRICBUZZ_XI_CACHE.get("photos") or {})
        for p in all_p:
            if CRICBUZZ_XI_CACHE.get("url") != expected_url:
                return
            if p.get("photoUrl"):
                continue
            prof_u = p.get("profileUrl") or ""
            if not prof_u:
                continue
            purl = _fetch_cricbuzz_profile_photo(prof_u)
            if purl:
                p["photoUrl"] = purl
                photos[p["name"].upper()] = purl
                changed = True
        if changed and CRICBUZZ_XI_CACHE.get("url") == expected_url:
            CRICBUZZ_XI_CACHE["photos"] = photos
            merged = dict(LATEST_DATA.get("playerPhotos") or {})
            merged.update(photos)
            LATEST_DATA["playerPhotos"] = merged
            t1_k = CRICBUZZ_XI_CACHE.get("t1_abbr") or LATEST_DATA["team1"].get("abbr") or "T1"
            t2_k = CRICBUZZ_XI_CACHE.get("t2_abbr") or LATEST_DATA["team2"].get("abbr") or "T2"
            LATEST_DATA["xi"] = {
                t1_k: list(CRICBUZZ_XI_CACHE.get("xi1") or []),
                t2_k: list(CRICBUZZ_XI_CACHE.get("xi2") or []),
            }
    except Exception as exc:
        print(f"[WARN] CB profile photo backfill error: {exc}")


def _parse_cricbuzz_xi_from_html(raw_cb_html, squads_url, crex_photos):
    soup = BeautifulSoup(raw_cb_html, "html.parser")
    meta_t1n, meta_t1a, meta_t2n, meta_t2a = _extract_cricbuzz_team_meta(raw_cb_html, soup)

    # Strategy 1: Exact Next.js JSON Playing XI (11+11, no bench, no coaches)
    try:
        j_lbl1, j_t1n, j_t1a, j_xi1, j_lbl2, j_t2n, j_t2a, j_xi2 = _parse_cricbuzz_json_xi(raw_cb_html)
        if len(j_xi1) >= 8 and len(j_xi2) >= 8:
            dom_photos, dom_urls = _build_cricbuzz_dom_photo_map(soup)
            for _p in (j_xi1 + j_xi2):
                _nm_u = (_p.get("name") or "").upper()
                _last = _nm_u.split()[-1] if _nm_u.split() else ""
                if not _p.get("profileUrl"):
                    _p["profileUrl"] = dom_urls.get(_nm_u, "")
                    if not _p["profileUrl"] and len(_last) >= 4:
                        for _k, _v in dom_urls.items():
                            if _nm_u in _k or _k in _nm_u or _k.split()[-1] == _last:
                                _p["profileUrl"] = _v
                                break
                if not _p.get("photoUrl"):
                    _cand = dom_photos.get(_nm_u, "") or crex_photos.get(_nm_u, "")
                    if not _cand and len(_last) >= 4:
                        for _mp in (dom_photos, crex_photos):
                            for _k, _v in _mp.items():
                                if _nm_u in _k or _k in _nm_u or _k.split()[-1] == _last:
                                    _cand = _v
                                    break
                            if _cand:
                                break
                    if _cand:
                        _p["photoUrl"] = _cand
            t1n = j_t1n or meta_t1n
            t1a = j_t1a or meta_t1a
            t2n = j_t2n or meta_t2n
            t2a = j_t2a or meta_t2a
            return j_xi1[:11], j_xi2[:11], t1n, t1a, t2n, t2a, j_lbl1, j_lbl2
    except Exception:
        pass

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
            txt_u = txt.upper()
            staff_words = ("COACH", "PHYSIO", "TRAINER", "MANAGER", "ANALYST", "MENTOR", "DOCTOR", "MASSEUR", "DIRECTOR", "SELECTOR", "CONDITIONING", "STRENGTH", "HEAD COACH", "BATTING COACH", "BOWLING COACH", "FIELDING COACH")
            if any(sw in txt_u for sw in staff_words) or any(sw in u for sw in staff_words):
                continue
            if not clean_nm or len(clean_nm) < 3 or len(clean_nm) > 40 or u in seen or u in ("HOME", "SERIES", "MATCHES", "TEAMS", "RANKINGS", "VIDEOS", "NEWS"):
                continue
            seen.add(u)
            img = a.select_one("img")
            purl = _extract_cricbuzz_img_src(img)
            if not purl:
                purl = find_crex_photo(u)
            href = a.get("href") or ""
            if href.startswith("/"):
                href = "https://www.cricbuzz.com" + href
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
        lft = sp_doc.select(".cb-play11-lft-col a[href*='/profiles/'], .cb-sqd-lft-col a[href*='/profiles/']")
        rt = sp_doc.select(".cb-play11-rt-col a[href*='/profiles/'], .cb-sqd-rt-col a[href*='/profiles/']")
        if lft and rt:
            return lft, rt
        grid_parents = []
        for div in sp_doc.select("div.grid, div.flex"):
            children = [c for c in div.find_all("div", recursive=False)]
            if len(children) == 2:
                c0_links = children[0].select("a[href*='/profiles/']")
                c1_links = children[1].select("a[href*='/profiles/']")
                if len(c0_links) >= 11 and len(c1_links) >= 11:
                    grid_parents.append((len(c0_links) + len(c1_links), c0_links, c1_links))
        if grid_parents:
            grid_parents.sort(key=lambda t: t[0])
            return grid_parents[0][1], grid_parents[0][2]
        return [], []

    def _is_interleaved_rows(links):
        if len(links) < 4:
            return False
        shared = 0
        for idx in range(0, min(len(links) - 1, 10), 2):
            p0 = links[idx].parent
            p1 = links[idx + 1].parent
            if p0 is p1:
                shared += 1
            elif p0 and p1 and p0.parent is p1.parent and len(p0.parent.select("a[href*='/profiles/']")) == 2:
                shared += 1
        return shared >= 2

    # Strategy 2: Classic / 2-column grid selectors (most reliable column separation)
    xi1, xi2 = [], []
    left, right = find_cb_playing_xi_columns(soup)
    if left and right:
        xi1, xi2 = parse_links(left, limit=11), parse_links(right, limit=11)

    # Strategy 3: Between "Playing XI" and "Bench" / "Support Staff" headings
    if len(xi1) < 11 or len(xi2) < 11:
        in_xi = False
        collected = []
        seen_hrefs = set()
        for el in soup.find_all(["h1", "h2", "h3", "h4", "div", "span", "a"]):
            if el.name == "a":
                if not in_xi:
                    continue
                href = (el.get("href") or "").strip()
                if "/profiles/" in href and href not in seen_hrefs:
                    seen_hrefs.add(href)
                    collected.append(el)
                    if len(collected) >= 22:
                        break
            else:
                direct_txt = " ".join(t.strip() for t in el.find_all(string=True, recursive=False)).strip().upper()
                if not direct_txt or len(direct_txt) > 30:
                    continue
                if direct_txt in ("PLAYING XI", "PLAYING 11"):
                    in_xi = True
                elif in_xi and direct_txt in ("BENCH", "SUBSTITUTES", "SUPPORT STAFF", "COACHES", "IMPACT PLAYERS"):
                    break
        if len(collected) >= 20:
            parsed_between = parse_links(collected, limit=22)
            if len(parsed_between) >= 20:
                if _is_interleaved_rows(collected):
                    xi1 = parsed_between[0::2][:11]
                    xi2 = parsed_between[1::2][:11]
                else:
                    xi1 = parsed_between[:11]
                    xi2 = parsed_between[11:22]

    # Strategy 4: Two separate team sections
    if len(xi1) < 8 or len(xi2) < 8:
        sec_blocks = []
        for div in soup.select("div.cb-col-50, div.grid > div, section"):
            ls = parse_links(div.select("a[href*='/profiles/']"), limit=11)
            if len(ls) >= 8:
                sec_blocks.append((div.get_text(" ", strip=True).upper()[:120], ls))
        uniq_blocks = []
        seen_first = set()
        for hdr, bl in sec_blocks:
            fp = bl[0]["name"].upper() if bl else ""
            if fp and fp not in seen_first:
                seen_first.add(fp)
                uniq_blocks.append((hdr, bl))
        if len(uniq_blocks) >= 2:
            xi1, xi2 = uniq_blocks[0][1][:11], uniq_blocks[1][1][:11]

    # Strategy 5: All non-bench profile links split 11 + 11
    if (len(xi1) == 0 and len(xi2) > 0) or (len(xi2) == 0 and len(xi1) > 0) or (not xi1 and not xi2):
        raw_links = []
        hit_bench = False
        for el in soup.find_all(["h1", "h2", "h3", "h4", "div", "span", "a"]):
            if el.name == "a":
                if hit_bench:
                    continue
                href = (el.get("href") or "").strip()
                if "/profiles/" not in href:
                    continue
                par = el.find_parent(["section", "div"])
                ptxt = par.get_text(" ", strip=True).upper()[:80] if par else ""
                if "SUPPORT STAFF" in ptxt or "COACH" in ptxt:
                    continue
                raw_links.append(el)
            else:
                dt = " ".join(t.strip() for t in el.find_all(string=True, recursive=False)).strip().upper()
                if dt in ("BENCH", "SUBSTITUTES", "SUPPORT STAFF", "COACHES", "IMPACT PLAYERS"):
                    hit_bench = True
        all_p = parse_links(raw_links, limit=30)
        if len(all_p) >= 22:
            xi1, xi2 = all_p[:11], all_p[11:22]
        elif len(all_p) >= 12:
            mid = min(11, len(all_p) // 2)
            xi1, xi2 = all_p[:mid], all_p[mid:mid + 11]
        elif all_p:
            xi1, xi2 = all_p[:11], []

    return xi1[:11], xi2[:11], meta_t1n, meta_t1a, meta_t2n, meta_t2a, meta_t1n, meta_t2n


def fetch_cricbuzz_playing_xi(url):
    if not REQUESTS_OK and not PLAYWRIGHT_OK:
        return {"ok": False, "error": "requests/playwright library not installed"}
    squads_url = normalize_cricbuzz_squads_url(url)
    hdrs = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    }
    raw_cb_html = ""
    fetch_err = ""
    if REQUESTS_OK:
        try:
            r = requests.get(squads_url, headers=hdrs, timeout=10)
            if r.status_code == 200:
                raw_cb_html = r.text
            else:
                fetch_err = f"Cricbuzz HTTP {r.status_code}"
        except Exception as exc:
            fetch_err = str(exc)

    crex_photos = dict(LATEST_DATA.get("playerPhotos") or {})
    xi1, xi2 = [], []
    t1n = t1a = t2n = t2a = lbl1 = lbl2 = ""
    if raw_cb_html:
        xi1, xi2, t1n, t1a, t2n, t2a, lbl1, lbl2 = _parse_cricbuzz_xi_from_html(raw_cb_html, squads_url, crex_photos)

    # Playwright fallback when HTTP response didn't contain full 11+11 Playing XI
    if (len(xi1) < 11 or len(xi2) < 11) and PLAYWRIGHT_OK:
        pw_html = _fetch_cricbuzz_html_playwright(squads_url)
        if pw_html:
            pw_xi1, pw_xi2, pt1n, pt1a, pt2n, pt2a, pl1, pl2 = _parse_cricbuzz_xi_from_html(pw_html, squads_url, crex_photos)
            if (len(pw_xi1) + len(pw_xi2)) > (len(xi1) + len(xi2)):
                xi1, xi2 = pw_xi1, pw_xi2
                t1n, t1a, t2n, t2a = pt1n or t1n, pt1a or t1a, pt2n or t2n, pt2a or t2a
                lbl1, lbl2 = pl1 or lbl1, pl2 or lbl2

    if not xi1 and not xi2:
        return {"ok": False, "error": fetch_err or "No Playing XI found on Cricbuzz URL", "xi1_count": 0, "xi2_count": 0}

    # Align xi1/xi2 to active CREX team1/team2 only when a real CREX match is already loaded
    cur_t1_n = (LATEST_DATA.get("team1", {}).get("name") or "").upper()
    cur_t1_a = (LATEST_DATA.get("team1", {}).get("abbr") or "").upper()
    cur_t2_n = (LATEST_DATA.get("team2", {}).get("name") or "").upper()
    cur_t2_a = (LATEST_DATA.get("team2", {}).get("abbr") or "").upper()
    has_crex_teams = bool(cur_t1_a and cur_t1_a not in ("TA", "TM", "") and cur_t2_a and cur_t2_a not in ("TB", "TM", ""))
    lbl1_u = (lbl1 or t1n or t1a or "").upper()
    if has_crex_teams and lbl1_u:
        is_t2_first = bool((cur_t2_n and cur_t2_n in lbl1_u) or (len(cur_t2_a) >= 2 and re.search(rf"\b{re.escape(cur_t2_a)}\b", lbl1_u)))
        is_t1_first = bool((cur_t1_n and cur_t1_n in lbl1_u) or (len(cur_t1_a) >= 2 and re.search(rf"\b{re.escape(cur_t1_a)}\b", lbl1_u)))
        if is_t2_first and not is_t1_first:
            xi1, xi2 = xi2, xi1
            t1n, t2n = t2n, t1n
            t1a, t2a = t2a, t1a

    # Reject known Cricbuzz green-stadium / default "cb" logo / og:image URLs
    _BAD_CB_TOKENS = (
        "c182026", "c182027", "c170661", "c170662", "c170659", "c170660", "c244970",
        "cb_logo", "cb-logo", "cricbuzz_logo", "cricbuzz-logo", "og-image", "og_image",
        "1200x630", "600x315", "placeholder", "default", "dummy", "silhouette", "stadium",
        "static.cricbuzz.com/images/", "no-image", "no-photo", "avatar", "share",
    )
    for _p in (xi1 + xi2):
        _u = (_p.get("photoUrl") or "").strip().lower()
        if _u and any(bt in _u for bt in _BAD_CB_TOKENS):
            _p["photoUrl"] = ""

    # Duplicate-URL filter: no two real players share the same photo URL
    url_counts = {}
    for _p in (xi1 + xi2):
        _u = (_p.get("photoUrl") or "").strip()
        if _u:
            url_counts[_u] = url_counts.get(_u, 0) + 1
    for _p in (xi1 + xi2):
        _u = (_p.get("photoUrl") or "").strip()
        if _u and url_counts.get(_u, 0) >= 2:
            _p["photoUrl"] = ""

    # Ensure strictly max 11 per team
    xi1 = xi1[:11]
    xi2 = xi2[:11]
    photos = {p["name"].upper(): p["photoUrl"] for p in (xi1 + xi2) if p.get("photoUrl")}

    # Fill team names & abbreviations from Cricbuzz when CREX isn't loaded yet
    if not has_crex_teams:
        if t1n:
            LATEST_DATA["team1"]["name"] = t1n
            LATEST_DATA["team1"]["short"] = t1n[:12]
        if t1a:
            LATEST_DATA["team1"]["abbr"] = t1a
        if t2n:
            LATEST_DATA["team2"]["name"] = t2n
            LATEST_DATA["team2"]["short"] = t2n[:12]
        if t2a:
            LATEST_DATA["team2"]["abbr"] = t2a

    t1_k = LATEST_DATA["team1"].get("abbr") or t1a or "T1"
    t2_k = LATEST_DATA["team2"].get("abbr") or t2a or "T2"
    CRICBUZZ_XI_CACHE.update({
        "url": squads_url,
        "t1_name": t1n or LATEST_DATA["team1"].get("name") or t1_k,
        "t1_abbr": t1_k,
        "t2_name": t2n or LATEST_DATA["team2"].get("name") or t2_k,
        "t2_abbr": t2_k,
        "xi1": xi1,
        "xi2": xi2,
        "photos": photos,
        "updated_at": time.time(),
    })
    LATEST_DATA["xi"] = {t1_k: xi1, t2_k: xi2}
    if photos:
        merged = dict(LATEST_DATA.get("playerPhotos") or {})
        merged.update(photos)
        LATEST_DATA["playerPhotos"] = merged
    missing_photos = any(not p.get("photoUrl") and p.get("profileUrl") for p in (xi1 + xi2))
    if missing_photos and REQUESTS_OK:
        threading.Thread(target=_backfill_cb_photos_bg, args=(squads_url,), daemon=True).start()
    return {
        "ok": True,
        "squads_url": squads_url,
        "team1": t1_k,
        "team2": t2_k,
        "xi1_count": len(xi1),
        "xi2_count": len(xi2),
        "photos_count": len(photos),
    }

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


def _parse_cricbuzz_json_points_table(html_text):
    """Parse modern Next.js Cricbuzz points table JSON embedded in <script> tags."""
    rows_out = []
    unesc = html_text.replace('\\"', '"').replace('\\\\', '\\')
    t1_ab = (LATEST_DATA.get("team1", {}).get("abbr") or "").upper()
    t2_ab = (LATEST_DATA.get("team2", {}).get("abbr") or "").upper()
    # Find each group block if present, else parse team entries directly
    pat_team = re.compile(
        r'"teamName"\s*:\s*"([^"]+)"[^{}]{0,400}?"matchesPlayed"\s*:\s*(\d+)',
        re.S,
    )
    seen = set()
    cur_group = ""
    for m in pat_team.finditer(unesc):
        # Look backwards briefly for groupName
        before = unesc[max(0, m.start() - 1200):m.start()]
        gm = list(re.finditer(r'"groupName"\s*:\s*"([^"]+)"', before))
        if gm:
            cur_group = gm[-1].group(1).strip().upper()
        chunk = unesc[m.start():min(len(unesc), m.end() + 500)]
        sm = re.search(r'"teamFullName"\s*:\s*"([^"]+)"', chunk)
        raw_short = m.group(1).strip().upper()
        # Keep Cricbuzz short code cleanly
        team_short = raw_short if len(raw_short) <= 6 else raw_short.split()[0][:6]
        key = (cur_group, team_short)
        if not team_short or key in seen:
            continue
        wm = re.search(r'"matchesWon"\s*:\s*(\d+)', chunk)
        lm = re.search(r'"matchesLost"\s*:\s*(\d+)', chunk)
        nrm = re.search(r'"noRes"\s*:\s*(\d+)', chunk)
        ptm = re.search(r'"points"\s*:\s*(\d+)', chunk)
        nrrm = re.search(r'"nrr"\s*:\s*"?([+-]?\d+(?:\.\d+)?)"?', chunk)
        p = m.group(2)
        w = wm.group(1) if wm else "0"
        l = lm.group(1) if lm else "0"
        nr = nrm.group(1) if nrm else "0"
        pts = ptm.group(1) if ptm else "0"
        nrr = nrrm.group(1) if nrrm else "0.000"
        seen.add(key)
        rank = str(len([x for x in rows_out if (x[9] if len(x) > 9 else "") == cur_group]) + 1)
        is_playing = bool(team_short and (team_short == t1_ab or team_short == t2_ab))
        rows_out.append([rank, team_short, p, w, l, nr, pts, nrr, is_playing, cur_group])
    return rows_out


def fetch_cricbuzz_points_table(points_url):
    if not REQUESTS_OK or not points_url:
        return []
    hdrs = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    }
    try:
        r = requests.get(points_url, headers=hdrs, timeout=8)
        if r.status_code != 200:
            return []
        html_text = r.text
        soup = BeautifulSoup(html_text, "html.parser")
    except Exception:
        return []

    rows_out = []
    cur_group = ""
    t1_ab = (LATEST_DATA.get("team1", {}).get("abbr") or "").upper()
    t2_ab = (LATEST_DATA.get("team2", {}).get("abbr") or "").upper()

    # 1. Classic HTML <table> parser
    for tbl in soup.select("table"):
        for tr in tbl.select("tr"):
            cells = [c.get_text(" ", strip=True) for c in tr.select("th, td")]
            if not cells:
                continue
            head_u = cells[0].upper()
            if ("GROUP" in head_u or "POOL" in head_u or "ELITE" in head_u) and len(cells) >= 3 and any(c.upper() == "PTS" for c in cells):
                cur_group = cells[0].strip().upper()
                continue
            if head_u in ("TEAMS", "TEAM", "POS", "#") or any(c.upper() == "PTS" for c in cells[:3]):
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

    # 2. Modern Cricbuzz embedded Next.js JSON parser
    if not rows_out:
        rows_out = _parse_cricbuzz_json_points_table(html_text)

    # 3. Tailwind div.grid / div.flex row parser
    if not rows_out:
        seen_g = set()
        for row in soup.select("div[class*='grid'], div[class*='flex']"):
            cols = [c.get_text(" ", strip=True) for c in row.find_all("div", recursive=False)]
            if len(cols) < 6 or len(cols) > 12:
                continue
            c0u = cols[0].upper()
            if ("GROUP" in c0u or "POOL" in c0u) and any(x.upper() == "PTS" for x in cols):
                cur_group = cols[0].strip().upper()
                continue
            nums = [c for c in cols if re.fullmatch(r"[+-]?\d+(?:\.\d+)?", c.strip())]
            if len(nums) >= 6:
                team_raw = next((c for c in cols if re.search(r"[A-Za-z]{2,}", c) and len(c) <= 20), "")
                if not team_raw or team_raw.upper() in ("TEAM", "TEAMS", "MATCHES", "PTS", "NRR"):
                    continue
                team_short = team_raw.split()[0].upper()[:6]
                key = (cur_group, team_short)
                if key in seen_g:
                    continue
                seen_g.add(key)
                # Last 6 numeric cells: P, W, L, NR, PTS, NRR
                p, w, l, nr, pts, nrr = nums[-6], nums[-5], nums[-4], nums[-3], nums[-2], nums[-1]
                rank = str(len([x for x in rows_out if (x[9] if len(x) > 9 else "") == cur_group]) + 1)
                is_playing = bool(team_short and (team_short == t1_ab or team_short == t2_ab))
                rows_out.append([rank, team_short, p, w, l, nr, pts, nrr, is_playing, cur_group])

    if rows_out:
        CRICBUZZ_XI_CACHE["points_url"] = points_url
        CRICBUZZ_XI_CACHE["pointsRows"] = rows_out
        CRICBUZZ_XI_CACHE["pts_updated_at"] = time.time()
        LATEST_DATA["pointsRows"] = rows_out
    return rows_out



def _parse_cricbuzz_json_scorecard_innings(html_text):
    """Extract ALL innings (Team 1 and Team 2) from Cricbuzz Next.js scorecard JSON."""
    unesc = html_text.replace('\\"', '"').replace('\\\\', '\\')
    bat_pattern = re.compile(
        r'"batName"\s*:\s*"([^"]+)"[^{}]{0,400}?"runs"\s*:\s*(\d+)[^{}]{0,120}?"balls"\s*:\s*(\d+)[^{}]{0,120}?"fours"\s*:\s*(\d+)[^{}]{0,120}?"sixes"\s*:\s*(\d+)[^{}]{0,160}?"strikeRate"\s*:\s*([\d.]+)',
        re.S,
    )
    bowl_pattern = re.compile(
        r'"bowlName"\s*:\s*"([^"]+)"[^{}]{0,300}?"overs"\s*:\s*([\d.]+)[^{}]{0,120}?"maidens"\s*:\s*(\d+)[^{}]{0,120}?"runs"\s*:\s*(\d+)[^{}]{0,120}?"wickets"\s*:\s*(\d+)[^{}]{0,160}?"economy"\s*:\s*([\d.]+)',
        re.S,
    )
    # Locate start index of each innings block via "batTeamDetails" or "inningsId"
    starts = [m.start() for m in re.finditer(r'"batTeamDetails"\s*:\s*\{', unesc)]
    if not starts:
        starts = [m.start() for m in re.finditer(r'"inningsId"\s*:\s*\d+', unesc)]
    if not starts:
        return []

    innings_list = []
    seen_sigs = set()
    for i, st in enumerate(starts):
        end = starts[i + 1] if (i + 1 < len(starts)) else min(len(unesc), st + 60000)
        seg = unesc[st:min(end, st + 60000)]

        tn_m = re.search(r'"batTeamName"\s*:\s*"([^"]+)"', seg)
        ts_m = re.search(r'"batTeamShortName"\s*:\s*"([^"]+)"', seg)
        team_name = (tn_m.group(1).strip() if tn_m else f"INNINGS {i + 1}")
        team_short = (ts_m.group(1).strip().upper() if ts_m else make_abbr(team_name))

        bat_rows, ytb_names, seen_bat = [], [], set()
        for m in bat_pattern.finditer(seg):
            nm = m.group(1).strip()
            if not nm or nm.upper() in seen_bat:
                continue
            chunk = seg[max(0, m.start() - 120):min(len(seg), m.end() + 260)]
            om = re.search(r'"outDesc"\s*:\s*"([^"]*)"', chunk)
            out_desc = om.group(1).strip() if om else ""
            r_val, b_val = m.group(2), m.group(3)
            seen_bat.add(nm.upper())
            if r_val == "0" and b_val == "0" and not out_desc:
                if nm not in ytb_names:
                    ytb_names.append(nm)
                continue
            is_no = (not out_desc) or bool(re.search(r"not out|batting", out_desc, re.I))
            bat_rows.append([
                nm,
                "NOT OUT" if is_no else out_desc,
                "",
                r_val,
                is_no,
                b_val,
                m.group(4),
                m.group(5),
                m.group(6),
            ])

        bowl_rows, seen_bowl = [], set()
        for m in bowl_pattern.finditer(seg):
            nm = m.group(1).strip()
            if not nm or nm.upper() in seen_bowl:
                continue
            seen_bowl.add(nm.upper())
            bowl_rows.append([nm, m.group(2), m.group(3), m.group(4), m.group(5), m.group(6)])

        if not bat_rows and not bowl_rows:
            continue

        extras_txt, total_txt = "", ""
        em = re.search(r'"extrasData"\s*:\s*\{[^{}]*"total"\s*:\s*(\d+)[^{}]*\}', seg)
        if em:
            extras_txt = em.group(1)
        tm = re.search(r'"scoreDetails"\s*:\s*\{[^{}]*"runs"\s*:\s*(\d+)[^{}]*"wickets"\s*:\s*(\d+)[^{}]*"overs"\s*:\s*([\d.]+)', seg)
        if tm:
            total_txt = f"{tm.group(1)}-{tm.group(2)} ({tm.group(3)} Ov)"

        sig = (team_short, total_txt, tuple(r[0] for r in bat_rows[:3]))
        if sig in seen_sigs:
            continue
        seen_sigs.add(sig)
        innings_list.append({
            "team": team_name,
            "short": team_short,
            "battingRows": bat_rows,
            "bowlingRows": bowl_rows,
            "extrasText": extras_txt,
            "totalText": total_txt,
            "yetToBat": ytb_names,
        })
    return innings_list


def _parse_cricbuzz_json_scorecard(html_text):
    """Parse modern Next.js Cricbuzz scorecard JSON embedded in <script> tags."""
    bat_rows, bowl_rows, ytb_names = [], [], []
    extras_txt, total_txt = "", ""
    # Unescape Next.js RSC escaped quotes so regex/JSON extraction works cleanly
    unesc = html_text.replace('\\"', '"').replace('\\\\', '\\')
    # Extract batsmen entries from batsmenData objects
    bat_pattern = re.compile(
        r'"batName"\s*:\s*"([^"]+)"[^{}]{0,400}?"runs"\s*:\s*(\d+)[^{}]{0,120}?"balls"\s*:\s*(\d+)[^{}]{0,120}?"fours"\s*:\s*(\d+)[^{}]{0,120}?"sixes"\s*:\s*(\d+)[^{}]{0,160}?"strikeRate"\s*:\s*([\d.]+)',
        re.S,
    )
    seen_bat = set()
    for m in bat_pattern.finditer(unesc):
        nm = m.group(1).strip()
        if not nm or nm.upper() in seen_bat:
            continue
        # Try to find nearby outDesc within the same object snippet
        chunk = unesc[max(0, m.start() - 120):min(len(unesc), m.end() + 260)]
        om = re.search(r'"outDesc"\s*:\s*"([^"]*)"', chunk)
        out_desc = om.group(1).strip() if om else ""
        r_val, b_val = m.group(2), m.group(3)
        seen_bat.add(nm.upper())
        # Players with 0 runs, 0 balls and no dismissal text have not batted yet
        if r_val == "0" and b_val == "0" and not out_desc:
            if nm not in ytb_names:
                ytb_names.append(nm)
            continue
        is_no = (not out_desc) or bool(re.search(r"not out|batting", out_desc, re.I))
        bat_rows.append([
            nm,
            "NOT OUT" if is_no else out_desc,
            "",
            r_val,
            is_no,
            b_val,
            m.group(4),
            m.group(5),
            m.group(6),
        ])

    # Extract bowlers entries from bowlersData objects
    bowl_pattern = re.compile(
        r'"bowlName"\s*:\s*"([^"]+)"[^{}]{0,300}?"overs"\s*:\s*([\d.]+)[^{}]{0,120}?"maidens"\s*:\s*(\d+)[^{}]{0,120}?"runs"\s*:\s*(\d+)[^{}]{0,120}?"wickets"\s*:\s*(\d+)[^{}]{0,160}?"economy"\s*:\s*([\d.]+)',
        re.S,
    )
    seen_bowl = set()
    for m in bowl_pattern.finditer(unesc):
        nm = m.group(1).strip()
        if not nm or nm.upper() in seen_bowl:
            continue
        seen_bowl.add(nm.upper())
        bowl_rows.append([nm, m.group(2), m.group(3), m.group(4), m.group(5), m.group(6)])

    em = re.search(r'"extrasData"\s*:\s*\{[^{}]*"total"\s*:\s*(\d+)[^{}]*\}', unesc)
    if em:
        extras_txt = em.group(1)
    tm = re.search(r'"scoreDetails"\s*:\s*\{[^{}]*"runs"\s*:\s*(\d+)[^{}]*"wickets"\s*:\s*(\d+)[^{}]*"overs"\s*:\s*([\d.]+)', unesc)
    if tm:
        total_txt = f"{tm.group(1)}-{tm.group(2)} ({tm.group(3)} Ov)"
    return bat_rows, bowl_rows, extras_txt, total_txt, ytb_names


def _parse_cricbuzz_grid_scorecard(soup):
    """Fallback parser for modern Cricbuzz Tailwind div.grid scorecard rows."""
    bat_rows, bowl_rows = [], []
    seen_b, seen_w = set(), set()
    for row in soup.select("div[class*='grid']"):
        cols = [c.get_text(" ", strip=True) for c in row.find_all("div", recursive=False)]
        if len(cols) < 5:
            continue
        name_col = cols[0].strip()
        if not name_col or len(name_col) > 80:
            continue
        nu = name_col.upper()
        if nu in ("BATTER", "BATTERS", "BATSMAN", "BOWLER", "BOWLERS", "EXTRAS", "TOTAL"):
            continue
        # Modern Cricbuzz batting row: [Batter+dismissal, R, B, 4s, 6s, SR]
        nums = [c for c in cols[1:] if re.fullmatch(r"\d+(?:\.\d+)?", c.strip())]
        if len(nums) >= 5 and re.fullmatch(r"\d+", nums[0]) and re.fullmatch(r"\d+", nums[1]):
            parts = name_col.split("  ", 1)
            nm = parts[0].strip()
            # If link exists inside first cell, prefer link text as clean player name
            a_el = row.select_one("a[href*='/profiles/']")
            if a_el:
                nm = a_el.get_text(" ", strip=True) or nm
                disp = name_col.replace(nm, "", 1).strip(" -")
            else:
                disp = parts[1].strip() if len(parts) > 1 else ""
            if nm and len(nm) >= 3 and nm.upper() not in seen_b and "." not in nums[0]:
                is_no = (not disp) or bool(re.search(r"not out|batting", disp, re.I))
                seen_b.add(nm.upper())
                bat_rows.append([nm, "NOT OUT" if is_no else disp, "", nums[0], is_no, nums[1], nums[2], nums[3], nums[4]])
        elif len(nums) >= 5 and ("." in nums[0] or re.fullmatch(r"\d+", nums[0])) and nm_ok(name_col):
            a_el = row.select_one("a[href*='/profiles/']")
            nm = (a_el.get_text(" ", strip=True) if a_el else name_col).strip()
            if nm and nm.upper() not in seen_w and nm.upper() not in seen_b:
                seen_w.add(nm.upper())
                bowl_rows.append([nm, nums[0], nums[1], nums[2], nums[3], nums[4]])
    return bat_rows, bowl_rows


def nm_ok(s):
    return bool(s and re.search(r"[A-Za-z]{3,}", s))


def fetch_cricbuzz_scorecard_and_table(url, fetch_table=True):
    if not REQUESTS_OK:
        return {"sc_ok": False, "error": "requests library not installed", "bat": 0, "bowl": 0, "pts": 0}
    u = (url or "").strip()
    pts_url = u if "points-table" in u.lower() else ""
    sc_url = normalize_cricbuzz_scorecard_url(u)
    if not sc_url and "cricbuzz.com" in u.lower():
        sc_url = u

    bat_rows, bowl_rows, ytb_names = [], [], []
    extras_txt, total_txt = "", ""
    last_err = ""
    hdrs = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    }

    if sc_url:
        try:
            r = requests.get(sc_url, headers=hdrs, timeout=8)
            if r.status_code != 200:
                last_err = f"Cricbuzz HTTP {r.status_code}"
            else:
                html_text = r.text
                soup = BeautifulSoup(html_text, "html.parser")
                if not pts_url:
                    pt_a = soup.select_one('a[href*="points-table"]')
                    if pt_a and pt_a.get("href"):
                        ph = pt_a["href"].strip()
                        pts_url = ("https://www.cricbuzz.com" + ph) if ph.startswith("/") else ph

                # 1. Classic Cricbuzz .cb-scrd-itms parser (ALL innings: Team 1 & Team 2)
                parsed_innings = []
                inns_blocks = soup.select("div[id^='innings_']")
                blocks_to_parse = inns_blocks if inns_blocks else [soup]
                for b_idx, blk in enumerate(blocks_to_parse):
                    b_bat, b_bowl, b_ytb = [], [], []
                    b_ext, b_tot = "", ""
                    hdr_el = blk.select_one(".cb-scrd-hdr-rw")
                    hdr_txt = hdr_el.get_text(" ", strip=True) if hdr_el else f"INNINGS {b_idx + 1}"
                    t_part = re.sub(r"\s+Innings.*$", "", hdr_txt, flags=re.I).strip()
                    for row in blk.select(".cb-scrd-itms"):
                        cols = [c.get_text(" ", strip=True) for c in row.find_all("div", recursive=False)]
                        if not cols:
                            continue
                        c0 = cols[0].strip()
                        c0u = c0.upper()
                        if c0u == "EXTRAS" and len(cols) >= 2:
                            b_ext = " ".join(x for x in cols[1:] if x).strip()
                            continue
                        if c0u == "TOTAL" and len(cols) >= 2:
                            b_tot = " ".join(x for x in cols[1:] if x).strip()
                            continue
                        if "YET TO BAT" in c0u:
                            for a in row.select("a"):
                                nm = a.get_text(" ", strip=True)
                                if nm and nm not in b_ytb:
                                    b_ytb.append(nm)
                            continue
                        if len(cols) >= 6 and re.fullmatch(r"\d+", cols[2] or "") and re.fullmatch(r"\d+", cols[3] or ""):
                            is_no = bool(re.search(r"not out|batting", cols[1] or "", re.I))
                            b_bat.append([c0, "NOT OUT" if is_no else cols[1], "", cols[2], is_no, cols[3], cols[4] or "--", cols[5] or "--", cols[6] if len(cols) > 6 else "--"])
                        elif len(cols) >= 5 and re.fullmatch(r"[\d.]+", cols[1] or "") and re.fullmatch(r"\d+", cols[2] or ""):
                            eco = cols[7] if len(cols) >= 8 else (cols[5] if len(cols) > 5 else "--")
                            b_bowl.append([c0, cols[1], cols[2], cols[3], cols[4], eco])
                    if b_bat or b_bowl:
                        parsed_innings.append({
                            "team": t_part or f"INNINGS {b_idx + 1}",
                            "short": make_abbr(t_part) if t_part else f"IN{b_idx + 1}",
                            "battingRows": b_bat,
                            "bowlingRows": b_bowl,
                            "extrasText": b_ext,
                            "totalText": b_tot,
                            "yetToBat": b_ytb,
                        })

                if parsed_innings:
                    last_in = parsed_innings[-1]
                    bat_rows = last_in["battingRows"]
                    bowl_rows = last_in["bowlingRows"]
                    extras_txt = last_in["extrasText"]
                    total_txt = last_in["totalText"]
                    ytb_names = last_in["yetToBat"]

                # 2. Modern Cricbuzz embedded Next.js JSON parser (ALL innings)
                if not parsed_innings:
                    j_inns = _parse_cricbuzz_json_scorecard_innings(html_text)
                    if j_inns:
                        parsed_innings = j_inns
                        last_in = parsed_innings[-1]
                        bat_rows = last_in["battingRows"]
                        bowl_rows = last_in["bowlingRows"]
                        extras_txt = last_in["extrasText"]
                        total_txt = last_in["totalText"]
                        ytb_names = last_in["yetToBat"]
                if not bat_rows:
                    jb, jw, je, jt, jy = _parse_cricbuzz_json_scorecard(html_text)
                    if jb:
                        bat_rows = jb
                        extras_txt = extras_txt or je
                        total_txt = total_txt or jt
                        ytb_names = ytb_names or jy
                    if jw and not bowl_rows:
                        bowl_rows = jw

                # 3. Fallback HTML <table> parser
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

                # 4. Fallback Tailwind div.grid parser
                if not bat_rows:
                    gb, gw = _parse_cricbuzz_grid_scorecard(soup)
                    if gb:
                        bat_rows = gb
                    if gw and not bowl_rows:
                        bowl_rows = gw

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
                    if parsed_innings:
                        CRICBUZZ_XI_CACHE["scorecardInnings"] = parsed_innings
                        LATEST_DATA["scorecardInnings"] = parsed_innings
                else:
                    last_err = "No scorecard rows found on Cricbuzz page"
        except Exception as exc:
            last_err = str(exc)
            print(f"[WARN] Cricbuzz scorecard fetch error: {exc}")

    pts_rows = fetch_cricbuzz_points_table(pts_url) if (fetch_table and pts_url) else (CRICBUZZ_XI_CACHE.get("pointsRows") or [])
    return {
        "sc_ok": bool(bat_rows or bowl_rows),
        "error": last_err if not (bat_rows or bowl_rows) else "",
        "bat": len(bat_rows),
        "bowl": len(bowl_rows),
        "pts": len(pts_rows),
        "scorecard_url": sc_url,
        "points_url": pts_url,
    }


def fetch_crex_scorecard_only(url):
    if not url:
        return {"ok": False, "error": "Empty CREX URL"}
    # CREX is an Angular SPA — if this URL is the active live match, reuse live Playwright rows directly
    if LATEST_DATA.get("battingRows") or LATEST_DATA.get("bowlingRows"):
        cur_url = (CONFIG.get("crex_url") or "").strip().rstrip("/")
        req_url = url.strip().rstrip("/")
        if cur_url and (cur_url == req_url or cur_url.split("/")[0:5] == req_url.split("/")[0:5]):
            bat = list(LATEST_DATA.get("battingRows") or [])
            bowl = list(LATEST_DATA.get("bowlingRows") or [])
            CRICBUZZ_XI_CACHE["sc_crex_url"] = url
            CRICBUZZ_XI_CACHE["sc_updated_at"] = time.time()
            return {"ok": True, "bat": len(bat), "bowl": len(bowl)}
    # Otherwise try HTTP fetch first, and if empty (SPA shell), switch CONFIG["crex_url"] so Playwright renders it
    if REQUESTS_OK:
        try:
            r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=8)
            if r.status_code == 200:
                parsed = parse_crex_html(r.text, url)
                bat = list(parsed.get("battingRows") or [])
                bowl = list(parsed.get("bowlingRows") or [])
                if bat or bowl:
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
                    CRICBUZZ_XI_CACHE["sc_crex_url"] = url
                    CRICBUZZ_XI_CACHE["sc_updated_at"] = time.time()
                    return {"ok": True, "bat": len(bat), "bowl": len(bowl)}
        except Exception:
            pass
    # Queue CREX URL in Playwright live scraper so Scorecard auto-populates on next tick
    CONFIG["crex_url"] = url
    CRICBUZZ_XI_CACHE["sc_crex_url"] = url
    CRICBUZZ_XI_CACHE["sc_updated_at"] = time.time()
    return {"ok": True, "bat": len(LATEST_DATA.get("battingRows") or []), "bowl": len(LATEST_DATA.get("bowlingRows") or []), "note": "Syncing via live browser..."}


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
        return jsonify({"ok": res.get("sc_ok", False), "bat": res.get("bat", 0), "bowl": res.get("bowl", 0), "error": res.get("error", ""), "source": "CB"}), (200 if res.get("sc_ok") else 502)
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
        return jsonify({"ok": bool(rows), "pts": len(rows), "source": src, "error": "" if rows else f"No table rows found on {src} URL (try direct points-table link)"}), (200 if rows else 502)
    return jsonify({"ok": False, "error": "Use a cricbuzz.com or crex.live URL"}), 400


@app.route("/api/set_cricbuzz_url", methods=["POST"])
def set_cricbuzz_url():
    url = ((request.get_json(silent=True) or {}).get("url") or "").strip()
    if not url or "cricbuzz.com" not in url.lower():
        return jsonify({"ok": False, "error": "Provide valid Cricbuzz match or points-table URL"}), 400
    if "points-table" in url.lower():
        pts_rows = fetch_cricbuzz_points_table(url)
        return jsonify({"ok": bool(pts_rows), "pts_count": len(pts_rows), "points_url": url}), (200 if pts_rows else 502)
    norm_url = normalize_cricbuzz_squads_url(url)
    if CRICBUZZ_XI_CACHE.get("url") != norm_url:
        CRICBUZZ_XI_CACHE["xi1"] = []
        CRICBUZZ_XI_CACHE["xi2"] = []
        CRICBUZZ_XI_CACHE["photos"] = {}
    res = fetch_cricbuzz_playing_xi(url)
    def _bg_cb_extra(_u=url):
        try:
            fetch_cricbuzz_scorecard_and_table(_u, fetch_table=True)
        except Exception:
            pass
    threading.Thread(target=_bg_cb_extra, daemon=True).start()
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
    FULL_XI_CACHE.update({"url": "", "t1_abbr": "", "t2_abbr": "", "xi1": [], "xi2": [], "photos": {}, "locked": False})
    XI_DEBUG.update({"status": "queued", "url": url, "sc_clicked": False, "error": "", "updated_at": datetime.now().strftime("%H:%M:%S")})
    return jsonify({"ok": True, "url": url})


if __name__ == "__main__":
    threading.Thread(target=scraper_loop, daemon=True).start()
    port = int(os.environ.get("PORT", 5000))
    print(f"[INFO] Auto-sync CREX server running on http://localhost:{port} (every 1s)")
    app.run(host="0.0.0.0", port=port, debug=False)
