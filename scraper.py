"""
CREX Live Cricket Scoreboard Scraper (Auto Score + Flags + Playing XI + Real Photos + Over Balls + Run Graph)
Polls live score every 1 second using Playwright headless Chromium.
Also scrapes the Playing XI / Info / Scorecard tabs automatically in a background tab
so Playing XI names, roles, and real player photos stay synced from CREX.

Run: python Scraper.py
Then open: http://localhost:5000
"""
import os
import re
import threading
import time
from urllib.parse import urlsplit, urlunsplit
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
    "xi_refresh_seconds": 25,
}

# Persistent per-match cache so Playing XI & Photos never get wiped during 1s live polls
MATCH_CACHE = {
    "match_sig": "",
    "player_photos": {},   # normalized_name -> photoUrl
    "xi": {},              # abbr -> [{"name": ..., "role": ..., "photoUrl": ...}]
    "last_xi_fetch": 0.0,
}

# Store cumulative score snapshots for live Run Graph (worm + over-by-over bars)
RUN_GRAPH_HISTORY = {
    "match_sig": "",
    "team1_overs": [],   # [{"over": 1, "runs": 8, "cum": 8}, ...]
    "team2_overs": [],
    "last_t1_ov": -1,
    "last_t1_runs": 0,
    "last_t2_ov": -1,
    "last_t2_runs": 0,
}

JUNK_WORDS = {
    "M", "C", "C:", "VC", "W", "O", "R", "B", "SR", "ECO", "ER", "BALL", "OVER",
    "LIVE", "CRICKET", "SCORE", "MATCH", "VS", "V", "IN", "AT", "BY", "ON", "TO",
    "4S", "6S", "DOT", "NO", "OUT", "YET", "TO BAT", "BAT", "BOWL", "RR", "CRR", "RRR",
    "INFO", "SCORECARD", "COMMENTARY", "SQUADS", "PLAYING XI", "BENCH", "STATS",
}

BAD_IMG_PARTS = (
    "data:image/svg", "placeholder", "silhouette", "no-img", "no_img",
    "default-avatar", "default_avatar", "default-player", "default_player",
    "blank.png", "blank.jpg", "transparent", "1x1", "flag", "/flags/",
    "team_logo", "team-logo", "logo_", "icon_", "sponsor", "banner",
)

LATEST_DATA = {
    "liveLabel": "LIVE",
    "centerStatus": "WAITING FOR CREX LINK",
    "stripStatus": "Paste CREX link in FX / Views -> Connect (1s)",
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
    "runGraph": {"team1": [], "team2": []},
    "team1": {
        "name": "TEAM A", "short": "TEAM A", "abbr": "TA",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "0.0", "logoUrl": "",
    },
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


def reset_match_state(url):
    MATCH_CACHE.update({
        "match_sig": url,
        "player_photos": {},
        "xi": {},
        "last_xi_fetch": 0.0,
    })
    RUN_GRAPH_HISTORY.update({
        "match_sig": url,
        "team1_overs": [],
        "team2_overs": [],
        "last_t1_ov": -1,
        "last_t1_runs": 0,
        "last_t2_ov": -1,
        "last_t2_runs": 0,
    })


def abs_img_url(src, allow_team=False):
    if not src:
        return ""
    src = str(src).strip()
    if "," in src and " " in src and not src.startswith("data:"):
        # Handle srcset: pick the last (usually highest resolution) candidate
        parts = [p.strip().split(" ")[0] for p in src.split(",") if p.strip()]
        if parts:
            src = parts[-1]
    low = src.lower()
    if low.startswith("data:image/svg") or "placeholder" in low or "silhouette" in low:
        return ""
    if "default" in low and ("avatar" in low or "player" in low or "user" in low):
        return ""
    if not allow_team and any(bad in low for bad in BAD_IMG_PARTS):
        return ""
    if src.startswith("http"):
        return src
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("/"):
        return "https://crex.live" + src
    return ""


def extract_img_from_tag(img_el, allow_team=False):
    if not img_el:
        return ""
    for attr in ("src", "data-src", "data-lazy-src", "data-original", "ng-src", "srcset"):
        val = img_el.get(attr)
        url = abs_img_url(val, allow_team=allow_team)
        if url:
            return url
    # Fallback: check inline CSS background-image
    style = img_el.get("style") or ""
    m = re.search(r"url\(['\"]?([^'\")]+)['\"]?\)", style, re.I)
    if m:
        return abs_img_url(m.group(1), allow_team=allow_team)
    return ""


def extract_img_from_container(container, allow_team=False):
    if not container:
        return ""
    for img in container.select("img"):
        u = extract_img_from_tag(img, allow_team=allow_team)
        if u:
            return u
    # Also check background-image on child divs
    for div in container.select("[style*='background']"):
        u = extract_img_from_tag(div, allow_team=allow_team)
        if u:
            return u
    return ""


def clean_player_name(raw):
    if not raw:
        return ""
    txt = str(raw)
    txt = re.sub(r"\((?:c|wk|vc|c\s*&\s*wk|sub|impact)\)", "", txt, flags=re.I)
    txt = txt.replace("*", "").replace("†", "").replace("•", " ")
    txt = re.sub(r"\s+", " ", txt).strip().upper()
    return txt


def match_photo_for_name(name, photos):
    if not name or not photos:
        return ""
    key = clean_player_name(name)
    if not key:
        return ""
    if key in photos:
        return photos[key]

    # Exact surname + first initial match (e.g. "R. PANT" <-> "RISHABH PANT")
    key_tokens = [t.strip(".") for t in key.split() if t.strip(".")]
    if not key_tokens:
        return ""
    k_first, k_last = key_tokens[0], key_tokens[-1]

    best_url = ""
    for pk, purl in photos.items():
        if not purl:
            continue
        p_norm = clean_player_name(pk)
        if key in p_norm or p_norm in key:
            return purl
        p_tokens = [t.strip(".") for t in p_norm.split() if t.strip(".")]
        if not p_tokens:
            continue
        p_first, p_last = p_tokens[0], p_tokens[-1]
        if len(k_last) >= 3 and k_last == p_last:
            if k_first[0] == p_first[0]:
                return purl
            if not best_url:
                best_url = purl
    return best_url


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
    u = clean_player_name(nm)
    if len(u) < 3 or len(u) > 32:
        return False
    if u in JUNK_WORDS or re.fullmatch(r"[\d\s\-/.()*]+", u):
        return False
    if any(k in u for k in (
        "BATTER", "BOWLER", "EXTRAS", "TOTAL", "YET TO BAT", "FALL OF",
        "PLAYING XI", "BENCH", "DID NOT BAT", "PARTNERSHIP", "MATCH INFO",
    )):
        return False
    return True


def infer_role(text, default_role="BAT"):
    u = (text or "").upper()
    if "WK" in u or "WICKET" in u or "KEEPER" in u:
        return "WK"
    if "ALL" in u or re.search(r"\bAR\b", u):
        return "AR"
    if "BOWL" in u:
        return "BOWL"
    if "BAT" in u:
        return "BAT"
    return default_role


def harvest_player_photos(soup, existing_photos):
    photos = dict(existing_photos or {})

    card_selectors = (
        ".batsmen-info-wrapper, .bowler-info-wrapper, .live-batsman-row, .live-bowler-row, "
        ".playingxi-card, .playingxi-card-row, .player-card, .squad-player, .batsmen-partnership > div, "
        "[class*='player-row'], [class*='batsman'], [class*='bowler'], [class*='playing-xi'] [class*='player'], "
        "[class*='playingxi'] [class*='card'], [class*='xi-card'], [class*='squad']"
    )
    for card in soup.select(card_selectors):
        nm_el = card.select_one(
            ".batsmen-name, .bowler-name, .player-name, .p-name, .name, .pl-name, a"
        )
        if not nm_el:
            continue
        nm = clean_player_name(nm_el.get_text(" ", strip=True))
        if not is_valid_player_name(nm):
            continue
        img_url = extract_img_from_container(card, allow_team=False)
        if img_url:
            photos[nm] = img_url

    # Extra fallback: any <img> with player-like src or valid player name alt text
    for img in soup.select("img"):
        alt = clean_player_name(img.get("alt") or "")
        url_img = extract_img_from_tag(img, allow_team=False)
        if not url_img:
            continue
        low = url_img.lower()
        looks_like_player_img = any(
            k in low for k in ("player", "cricketvectors", "headshot", "profile", "jersey", "dp_")
        )
        if is_valid_player_name(alt) and (looks_like_player_img or alt not in photos):
            photos[alt] = url_img

    return photos


def extract_playing_xi_from_soup(soup, t1_abbr, t2_abbr, photos):
    """Extract Playing XI grouped by team whenever present on Live, Info, or Playing XI tab."""
    t1_key = t1_abbr or "T1"
    t2_key = t2_abbr or "T2"
    team_xi = {}

    # Method 1: Structured team sections (e.g., Playing XI tab with 2 team blocks)
    section_selectors = (
        ".playingxi-wrapper, .playing-xi-container, .playingxi-team, "
        "[class*='playingxi'] > div, [class*='playing-xi'] > div, [class*='squad-team']"
    )
    sections = soup.select(section_selectors)
    team_buckets = []
    for sec in sections:
        cards = sec.select(
            ".playingxi-card, .playingxi-card-row, .squad-player, .player-card, "
            "[class*='player-card'], [class*='xi-card']"
        )
        if len(cards) < 5:
            continue
        players = []
        seen = set()
        for card in cards:
            nm_el = card.select_one(".player-name, .p-name, .pl-name, .name, a")
            if not nm_el:
                continue
            nm = clean_player_name(nm_el.get_text(" ", strip=True))
            if not is_valid_player_name(nm) or nm in seen:
                continue
            seen.add(nm)
            role_el = card.select_one(".player-role, .role, .p-role, [class*='role']")
            role = infer_role(role_el.get_text(" ", strip=True) if role_el else card.get_text(" ", strip=True))
            purl = extract_img_from_container(card, allow_team=False) or match_photo_for_name(nm, photos)
            if purl:
                photos[nm] = purl
            players.append({"name": nm, "role": role, "photoUrl": purl})
        if players:
            # Try to match section header text to team1 or team2
            sec_head = sec.get_text(" ", strip=True)[:120].upper()
            target_key = None
            if t1_key in sec_head and t2_key not in sec_head:
                target_key = t1_key
            elif t2_key in sec_head and t1_key not in sec_head:
                target_key = t2_key
            team_buckets.append((target_key, players[:11]))

    if len(team_buckets) >= 2:
        for idx, (key, pls) in enumerate(team_buckets[:2]):
            final_key = key or (t1_key if idx == 0 else t2_key)
            if final_key not in team_xi:
                team_xi[final_key] = pls
        return team_xi

    # Method 2: Flat list of Playing XI cards (first 11 -> team1, next 11 -> team2)
    flat_players = []
    seen = set()
    for card in soup.select(
        ".playingxi-card, .playingxi-card-row, .squad-player, .player-card, "
        "[class*='playing-xi'] [class*='player'], [class*='playingxi'] [class*='card']"
    ):
        nm_el = card.select_one(".player-name, .p-name, .pl-name, .name, a")
        if not nm_el:
            continue
        nm = clean_player_name(nm_el.get_text(" ", strip=True))
        if not is_valid_player_name(nm) or nm in seen:
            continue
        seen.add(nm)
        role_el = card.select_one(".player-role, .role, .p-role, [class*='role']")
        role = infer_role(role_el.get_text(" ", strip=True) if role_el else card.get_text(" ", strip=True))
        purl = extract_img_from_container(card, allow_team=False) or match_photo_for_name(nm, photos)
        if purl:
            photos[nm] = purl
        flat_players.append({"name": nm, "role": role, "photoUrl": purl})
        if len(flat_players) >= 22:
            break

    if len(flat_players) >= 11:
        team_xi[t1_key] = flat_players[:11]
        if len(flat_players) > 11:
            team_xi[t2_key] = flat_players[11:22]
        return team_xi

    return {}


def build_crex_info_urls(base_url):
    """Given a CREX match URL (e.g. .../live), return candidate URLs that show Playing XI."""
    if not base_url or "crex" not in base_url.lower():
        return []
    parts = urlsplit(base_url)
    path = parts.path.rstrip("/")
    candidates = []
    if re.search(r"/(live|scorecard|commentary|info|squads)$", path, re.I):
        stem = re.sub(r"/(live|scorecard|commentary|info|squads)$", "", path, flags=re.I)
        for suffix in ("/info", "/scorecard"):
            candidates.append(urlunsplit((parts.scheme, parts.netloc, stem + suffix, "", "")))
    else:
        candidates.append(urlunsplit((parts.scheme, parts.netloc, path + "/info", "", "")))
    return candidates


def update_run_graph(team_key, runs, overs_text):
    try:
        ov_int = int(float(overs_text))
    except Exception:
        return
    if ov_int <= 0 and runs <= 0:
        return
    arr = RUN_GRAPH_HISTORY[f"{team_key}_overs"]
    last_ov_key = f"last_{'t1' if team_key == 'team1' else 't2'}_ov"
    last_r_key = f"last_{'t1' if team_key == 'team1' else 't2'}_runs"
    prev_ov = RUN_GRAPH_HISTORY[last_ov_key]
    prev_r = RUN_GRAPH_HISTORY[last_r_key]

    if ov_int > prev_ov:
        diff = max(0, runs - prev_r) if prev_ov >= 0 else runs
        if ov_int - prev_ov > 1 and prev_ov >= 0:
            gap = ov_int - prev_ov
            per = round(diff / gap)
            for k in range(prev_ov + 1, ov_int + 1):
                cum = runs if k == ov_int else prev_r + per * (k - prev_ov)
                arr.append({"over": k, "runs": per, "cum": cum})
        else:
            arr.append({"over": ov_int, "runs": diff, "cum": runs})
        RUN_GRAPH_HISTORY[last_ov_key] = ov_int
        RUN_GRAPH_HISTORY[last_r_key] = runs
    elif ov_int == prev_ov and arr and runs >= prev_r:
        arr[-1]["cum"] = runs
        if len(arr) >= 2:
            arr[-1]["runs"] = max(0, runs - arr[-2]["cum"])
        else:
            arr[-1]["runs"] = runs
        RUN_GRAPH_HISTORY[last_r_key] = runs

    if len(arr) > 50:
        del arr[:-50]


def parse_crex_html(html, url=""):
    soup = BeautifulSoup(html, "html.parser")
    data = {
        k: (dict(v) if isinstance(v, dict) else list(v) if isinstance(v, list) else v)
        for k, v in LATEST_DATA.items()
    }
    text_all = soup.get_text(" ", strip=True)

    # Reset caches if user switched to a different match URL
    if url and MATCH_CACHE["match_sig"] != url:
        reset_match_state(url)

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
        m = re.search(
            r"([A-Za-z][A-Za-z0-9\s\-&]{1,22}?)\s+vs?\s+([A-Za-z][A-Za-z0-9\s\-&]{1,22}?)"
            r"(?:\s*[,|\-•]|\s+\d|\s+LIVE|\s+Match|$)",
            cand, re.I
        )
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
        data["team1"]["short"] = t1_name_found[:10]
        data["team1"]["abbr"] = make_abbr(t1_name_found)
    if t2_name_found:
        data["team2"]["name"] = t2_name_found
        data["team2"]["short"] = t2_name_found[:10]
        data["team2"]["abbr"] = make_abbr(t2_name_found)

    # 2. Extract Unique Team Scores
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
        update_run_graph("team1", r, ov)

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
        r, w, ov = found_scores[1]
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"] = r, w, ov
        data["team2"]["balls"] = overs_to_balls(ov)
        data["team2"]["displayScore"] = f"{r}-{w}"
        data["team2"]["displayOv"] = f"({ov})"
        update_run_graph("team2", r, ov)
    else:
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"], data["team2"]["balls"] = 0, 0, "0.0", 0
        data["team2"]["displayScore"] = f"TARGET {target_val}" if target_val else "YET TO BAT"
        data["team2"]["displayOv"] = ""

    # 3. Extract Team Flag / Logo URLs
    logo_urls = []
    for img in soup.select(
        ".team-logo img, .team-flag img, .live-score-card img, "
        "img[class*='team'], img[class*='flag'], img[alt*='flag' i], "
        "img[src*='team' i], img[src*='flag' i]"
    ):
        src = extract_img_from_tag(img, allow_team=True)
        if src and src not in logo_urls and "player" not in src.lower():
            logo_urls.append(src)
        if len(logo_urls) >= 2:
            break
    if len(logo_urls) >= 1:
        data["team1"]["logoUrl"] = logo_urls[0]
    if len(logo_urls) >= 2:
        data["team2"]["logoUrl"] = logo_urls[1]

    # 4. Match Status
    status_candidates = []
    for el in soup.select(".result-box, .final-result, .match-status, .toss-text, .need-text, .match-info"):
        st = re.sub(r"\s+", " ", el.get_text(" ", strip=True))
        if st and st.upper() not in JUNK_WORDS and len(st) >= 4:
            status_candidates.append(st)

    preferred = [
        s for s in status_candidates
        if re.search(r"need|lead|won|opt|trail|stump|drink|inning|lunch|tea|delay|rain", s, re.I)
    ]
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

    # 6. Harvest ALL real player photos and merge into persistent MATCH_CACHE
    photos = harvest_player_photos(soup, MATCH_CACHE["player_photos"])
    MATCH_CACHE["player_photos"] = photos
    data["playerPhotos"] = dict(photos)

    # 7. Live 2 Batsmen (name, runs, balls, 4s, 6s, SR, real photoUrl)
    bat_rows = soup.select(
        ".batsmen-partnership .batsmen-info-wrapper, .live-batsman-row, "
        ".batsmen-info-wrapper, [class*='batsman-info'], [class*='batsmen-row']"
    )
    valid_bats = []
    for row in bat_rows:
        name_el = row.select_one(".batsmen-name, .player-name, .p-name, .pl-name, .name, a")
        if not name_el:
            continue
        raw_nm = name_el.get_text(" ", strip=True)
        nm_clean = clean_player_name(raw_nm)
        if not is_valid_player_name(nm_clean):
            continue
        if any(b["name"] == nm_clean for b in valid_bats):
            continue
        stat_el = row.select_one(".batsmen-score, .player-score, .score")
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
        purl = extract_img_from_container(row, allow_team=False) or match_photo_for_name(nm_clean, photos)
        if purl:
            photos[nm_clean] = purl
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

    # 8. Live Bowler (name, wickets, runs, overs, eco, real photoUrl)
    bowl_candidates = soup.select(
        ".bowler-info-wrapper, .live-bowler-row, .bowler-row, "
        "[class*='bowler-info'], [class*='bowler-card'], [class*='bowler']"
    )
    for b_el in bowl_candidates:
        nm_el = b_el.select_one(".bowler-name, .player-name, .p-name, .pl-name, .name, a")
        if not nm_el:
            continue
        nm = clean_player_name(nm_el.get_text(" ", strip=True))
        if not is_valid_player_name(nm):
            continue
        if nm in (data["bat1"]["name"], data["bat2"]["name"]):
            continue
        txt = b_el.get_text(" ", strip=True)
        fig = parse_bowl_figure(txt)
        purl = extract_img_from_container(b_el, allow_team=False) or match_photo_for_name(nm, photos)
        if purl:
            photos[nm] = purl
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

    # 11. Live Scorecard rows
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

    # 12. Playing XI extraction & persistent cache merge
    t1_key = data["team1"]["abbr"] or "T1"
    t2_key = data["team2"]["abbr"] or "T2"
    fresh_xi = extract_playing_xi_from_soup(soup, t1_key, t2_key, photos)
    if fresh_xi:
        for k, pls in fresh_xi.items():
            if pls:
                MATCH_CACHE["xi"][k] = pls
    elif not MATCH_CACHE["xi"]:
        # Only build a small fallback if we don't have a real Playing XI cached yet
        fallback_seen = set()
        t1_xi, t2_xi = [], []
        for b in valid_bats:
            u = b["name"]
            if u not in fallback_seen:
                fallback_seen.add(u)
                t1_xi.append({"name": b["name"], "role": "BAT", "photoUrl": b.get("photoUrl", "")})
        for row in bat_table_rows:
            nm = clean_player_name(row[0])
            if is_valid_player_name(nm) and nm not in fallback_seen:
                fallback_seen.add(nm)
                t1_xi.append({"name": nm, "role": "BAT", "photoUrl": match_photo_for_name(nm, photos)})
        if data["bowler"]["name"] != "BOWLER":
            u = data["bowler"]["name"]
            if u not in fallback_seen:
                fallback_seen.add(u)
                t2_xi.append({"name": data["bowler"]["name"], "role": "BOWL", "photoUrl": data["bowler"].get("photoUrl", "")})
        for row in bowl_table_rows:
            nm = clean_player_name(row[0])
            if is_valid_player_name(nm) and nm not in fallback_seen:
                fallback_seen.add(nm)
                t2_xi.append({"name": nm, "role": "BOWL", "photoUrl": match_photo_for_name(nm, photos)})
        if t1_xi or t2_xi:
            MATCH_CACHE["xi"] = {t1_key: t1_xi[:11], t2_key: t2_xi[:11]}

    # Backfill latest harvested photos into cached Playing XI + bottom 3 cards every poll
    for k, pls in MATCH_CACHE["xi"].items():
        for pl in pls:
            if not pl.get("photoUrl"):
                pl["photoUrl"] = match_photo_for_name(pl["name"], photos)
    for slot in ("bat1", "bat2", "bowler"):
        if not data[slot].get("photoUrl"):
            data[slot]["photoUrl"] = match_photo_for_name(data[slot].get("name", ""), photos)

    MATCH_CACHE["player_photos"] = photos
    data["playerPhotos"] = dict(photos)
    data["xi"] = {k: list(v) for k, v in MATCH_CACHE["xi"].items()}

    data["runGraph"] = {
        "team1": list(RUN_GRAPH_HISTORY["team1_overs"]),
        "team2": list(RUN_GRAPH_HISTORY["team2_overs"]),
    }
    data["source_url"] = CONFIG["crex_url"]
    data["updated_at"] = time.strftime("%H:%M:%S")
    return data


def sync_xi_from_info_tab(xi_page, base_url):
    """Fetch Playing XI & player photos from CREX Info/Scorecard tabs without interrupting live 1s polling."""
    if not xi_page or not base_url:
        return
    t1_key = LATEST_DATA["team1"].get("abbr") or "T1"
    t2_key = LATEST_DATA["team2"].get("abbr") or "T2"

    # Try direct /info and /scorecard URLs
    for candidate_url in build_crex_info_urls(base_url):
        try:
            xi_page.goto(candidate_url, wait_until="domcontentloaded", timeout=25000)
            time.sleep(2.5)
            # Click Playing XI button/tab if present
            for label in ("Playing XI", "Squads", "Info"):
                try:
                    btn = xi_page.get_by_text(label, exact=False).first
                    if btn.is_visible(timeout=1500):
                        btn.click(timeout=2000)
                        time.sleep(1.5)
                except Exception:
                    pass
            html = xi_page.content()
            soup = BeautifulSoup(html, "html.parser")
            photos = harvest_player_photos(soup, MATCH_CACHE["player_photos"])
            MATCH_CACHE["player_photos"] = photos
            found_xi = extract_playing_xi_from_soup(soup, t1_key, t2_key, photos)
            if found_xi:
                for k, pls in found_xi.items():
                    if len(pls) >= len(MATCH_CACHE["xi"].get(k, [])):
                        MATCH_CACHE["xi"][k] = pls
                print(f"[INFO] Synced Playing XI from {candidate_url}: "
                      f"{ {k: len(v) for k, v in MATCH_CACHE['xi'].items()} } "
                      f"({len(photos)} photos)")
                if all(len(v) >= 11 for v in MATCH_CACHE["xi"].values()) and len(MATCH_CACHE["xi"]) >= 2:
                    break
        except Exception as exc:
            print(f"[WARN] XI tab sync failed on {candidate_url}: {exc}")

    MATCH_CACHE["last_xi_fetch"] = time.time()


def scraper_loop():
    if not PLAYWRIGHT_OK:
        print("[WARN] Playwright not installed. Run: pip install playwright && playwright install chromium")
        return
    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        live_page = browser.new_page(viewport={"width": 1280, "height": 900})
        xi_page = browser.new_page(viewport={"width": 1280, "height": 900})
        loaded_url = None
        while True:
            url = CONFIG["crex_url"]
            if "REPLACE_WITH_YOUR_MATCH_URL" in url:
                time.sleep(2)
                continue
            try:
                if loaded_url != url:
                    print(f"[INFO] Loading {url}")
                    reset_match_state(url)
                    live_page.goto(url, wait_until="domcontentloaded", timeout=30000)
                    loaded_url = url
                    time.sleep(3.0)
                    # Parse live page once first so team abbreviations are known
                    LATEST_DATA.update(parse_crex_html(live_page.content(), url))
                    # Immediately fetch Playing XI + real player photos from CREX Info tab
                    sync_xi_from_info_tab(xi_page, url)

                html = live_page.content()
                LATEST_DATA.update(parse_crex_html(html, url))

                # Periodically refresh Playing XI photos if incomplete or stale
                xi_counts = [len(v) for v in MATCH_CACHE["xi"].values()]
                xi_missing = len(xi_counts) < 2 or any(c < 11 for c in xi_counts)
                elapsed = time.time() - MATCH_CACHE["last_xi_fetch"]
                if xi_missing and elapsed > CONFIG["xi_refresh_seconds"]:
                    sync_xi_from_info_tab(xi_page, url)
            except Exception as exc:
                print(f"[ERR] Scrape failed: {exc}")
            time.sleep(CONFIG["poll_seconds"])


@app.route("/")
def serve_overlay():
    if os.path.exists("index.html"):
        return send_from_directory(".", "index.html")
    if os.path.exists("16_9 Animated Cricket Live Scoreboard (3).html"):
        return send_from_directory(".", "16_9 Animated Cricket Live Scoreboard (3).html")
    return "Place index.html next to Scraper.py", 404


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
    reset_match_state(url)
    return jsonify({"ok": True, "url": url})


if __name__ == "__main__":
    threading.Thread(target=scraper_loop, daemon=True).start()
    print("[INFO] Auto-sync CREX server running on http://localhost:5000 (every 1s)")
    app.run(host="0.0.0.0", port=5000, debug=False)
