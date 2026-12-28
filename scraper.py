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
import urllib.request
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
    "scorecard_refresh_seconds": 10,
}

# Persistent per-match cache so Playing XI & Photos never get wiped during 1s live polls
MATCH_CACHE = {
    "match_sig": "",
    "player_photos": {},   # normalized_name -> photoUrl
    "team_logos": {},      # "team1" / "team2" / abbr -> logoUrl
    "xi": {},              # abbr -> [{"name": ..., "role": ..., "photoUrl": ...}]
    "batting_rows": [],
    "bowling_rows": [],
    "last_bowler": None,   # cached active bowler dict
    "last_xi_fetch": 0.0,
    "last_sc_fetch": 0.0,
    # Locked innings & side mapping so 1st innings team stays on LEFT (team1)
    # and chasing team stays on RIGHT (team2) and keeps updating live.
    "innings": 1,
    "first_innings_team": "",
    "first_innings_name": "",
    "first_innings_score": None,   # {"runs": r, "wickets": w, "oversText": ov, "balls": b}
    "second_innings_team": "",
    "second_innings_name": "",
    "second_innings_score": None,
    "batting_team": "",
    "bowling_team": "",
    "target": "",
    "match_format": "",
    "player_profile_urls": {},
    "player_stats_cache": {},
    "venue_name": "",
    "pitch_report": {},
    "head_to_head": {"t1Wins": 0, "t2Wins": 0, "matches": []},
    "team_form": {"team1": [], "team2": []},
    "team_comparison": {},
    "points_table": [],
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
    "liveLabel": "",
    "centerStatus": "",
    "stripStatus": "",
    "crr": "",
    "pship": "",
    "rrr": "",
    "nextBat": "",
    "lastWkt": "",
    "overLabel": "",
    "overBalls": [],
    "overRunsText": "",
    "lastEvent": "",
    "lastBall": "",
    "playerPhotos": {},
    "battingRows": [],
    "bowlingRows": [],
    "xi": {},
    "venueName": "",
    "pitchReport": {
        "matches": "", "winBatFirstPct": "", "winBowlFirstPct": "",
        "avg1st": "", "avg2nd": "", "highestTotal": "", "lowestTotal": "", "highestChased": "",
        "paceWkts": "", "spinWkts": "", "pacePct": "", "spinPct": "",
    },
    "headToHead": {"t1Wins": 0, "t2Wins": 0, "matches": []},
    "teamForm": {"team1": [], "team2": []},
    "teamComparison": {
        "overall": {"played": ["--", "--"], "winPct": ["--", "--"], "avg": ["--", "--"], "high": ["--", "--"], "low": ["--", "--"]},
        "onVenue": {"played": ["--", "--"], "winPct": ["--", "--"], "avg": ["--", "--"], "high": ["--", "--"], "low": ["--", "--"]},
    },
    "pointsTable": [],
    "runGraph": {"team1": [], "team2": []},
    "team1": {
        "name": "", "short": "", "abbr": "",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "", "logoUrl": "",
    },
    "innings": 1,
    "matchFormat": "T20",
    "battingTeam": "",
    "bowlingTeam": "",
    "target": "",
    "team2": {
        "name": "", "short": "", "abbr": "",
        "runs": 0, "wickets": 0, "balls": 0, "oversText": "", "logoUrl": "",
        "displayScore": "", "displayOv": "",
    },
    "bat1": {"name": "", "runs": 0, "balls": 0, "fours": 0, "sixes": 0, "sr": "", "striker": False, "photoUrl": ""},
    "bat2": {"name": "", "runs": 0, "balls": 0, "fours": 0, "sixes": 0, "sr": "", "striker": True, "photoUrl": ""},
    "bowler": {"name": "", "wickets": 0, "runs": 0, "balls": 0, "oversText": "", "eco": "", "photoUrl": ""},
    "source_url": CONFIG["crex_url"],
    "updated_at": "",
}


def reset_match_state(url):
    MATCH_CACHE.update({
        "match_sig": url,
        "player_photos": {},
        "team_logos": {},
        "xi": {},
        "batting_rows": [],
        "bowling_rows": [],
        "last_bowler": None,
        "last_xi_fetch": 0.0,
        "last_sc_fetch": 0.0,
        "innings": 1,
        "first_innings_team": "",
        "first_innings_name": "",
        "first_innings_score": None,
        "second_innings_team": "",
        "second_innings_name": "",
        "second_innings_score": None,
        "batting_team": "",
        "bowling_team": "",
        "target": "",
        "match_format": "",
        "player_profile_urls": {},
        "player_stats_cache": {},
        "venue_name": "",
        "pitch_report": {},
        "head_to_head": {"t1Wins": 0, "t2Wins": 0, "matches": []},
        "team_form": {"team1": [], "team2": []},
        "team_comparison": {},
        "points_table": [],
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


KNOWN_TEAM_ABBR = {
    "INDIA": "IND", "IND": "IND",
    "SRI LANKA": "SL", "SRILANKA": "SL", "SL": "SL",
    "AUSTRALIA": "AUS", "AUS": "AUS",
    "ENGLAND": "ENG", "ENG": "ENG",
    "PAKISTAN": "PAK", "PAK": "PAK",
    "NEW ZEALAND": "NZ", "NZ": "NZ",
    "SOUTH AFRICA": "SA", "RSA": "SA", "SA": "SA",
    "BANGLADESH": "BAN", "BAN": "BAN",
    "AFGHANISTAN": "AFG", "AFG": "AFG",
    "WEST INDIES": "WI", "WI": "WI",
    "ZIMBABWE": "ZIM", "ZIM": "ZIM",
    "IRELAND": "IRE", "IRE": "IRE",
    "SCOTLAND": "SCO", "SCO": "SCO",
    "NETHERLANDS": "NED", "NED": "NED",
    "NEPAL": "NEP", "NEP": "NEP",
    "UNITED ARAB EMIRATES": "UAE", "UAE": "UAE",
    "OMAN": "OMA", "NAMIBIA": "NAM", "USA": "USA", "UNITED STATES": "USA",
    "CHENNAI SUPER KINGS": "CSK", "CSK": "CSK",
    "MUMBAI INDIANS": "MI", "MI": "MI",
    "ROYAL CHALLENGERS BENGALURU": "RCB", "ROYAL CHALLENGERS BANGALORE": "RCB", "RCB": "RCB",
    "KOLKATA KNIGHT RIDERS": "KKR", "KKR": "KKR",
    "SUNRISERS HYDERABAD": "SRH", "SRH": "SRH",
    "RAJASTHAN ROYALS": "RR", "RR": "RR",
    "DELHI CAPITALS": "DC", "DC": "DC",
    "PUNJAB KINGS": "PBKS", "PBKS": "PBKS",
    "GUJARAT TITANS": "GT", "GT": "GT",
    "LUCKNOW SUPER GIANTS": "LSG", "LSG": "LSG",
}

TEAM_JUNK_SUFFIXES = (
    "HIGHLIGHTS", "HIGHLIGHT", "SCORECARD", "COMMENTARY", "LIVE", "SCORE",
    "MATCH", "SERIES", "TODAY", "INNINGS", "SUMMARY", "SQUAD", "SQUADS",
    "PREVIEW", "RESULT", "REPORT", "T20I", "T20", "ODI", "TEST", "VS", "V",
)


def make_abbr(name):
    nm = clean_team_name(name)
    if not nm:
        return "TM"
    # Strip junk suffix words like "HIGHLIGHTS", "LIVE", "SCORE", etc. so "IND HIGHLIGHTS" never becomes "IH"
    tokens = [t for t in nm.split() if t not in TEAM_JUNK_SUFFIXES]
    cleaned = " ".join(tokens).strip() or nm
    if cleaned in KNOWN_TEAM_ABBR:
        return KNOWN_TEAM_ABBR[cleaned]
    for full_name, abbr in sorted(KNOWN_TEAM_ABBR.items(), key=lambda x: -len(x[0])):
        if len(full_name) >= 4 and full_name in cleaned:
            return abbr
    parts = cleaned.split()
    if len(parts) == 1:
        return parts[0][:4].upper()
    return "".join(w[0] for w in parts[:3]).upper()


def parse_score_tuple(text):
    m = re.search(r"(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(?([\d.]+)?\)?", text or "")
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), (m.group(3) or "0.0")


def parse_bowl_figure(text):
    txt = text or ""
    # Match "1-24 (3.2)", "1/24 3.2", "0-23(1.5)"
    m = re.search(r"(\d{1,2})\s*[-/]\s*(\d{1,3})\s*\(\s*(\d+(?:\.\d)?)\s*\)", txt)
    if m:
        return int(m.group(1)), int(m.group(2)), m.group(3)
    m2 = re.search(r"(\d{1,2})\s*[-/]\s*(\d{1,3})\s+(\d+(?:\.\d)?)\b", txt)
    if m2:
        return int(m2.group(1)), int(m2.group(2)), m2.group(3)
    return None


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
    if len(u) < 3 or len(u) > 42:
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
        "[class*='playingxi'] > div, [class*='playing-xi'] > div, [class*='squad-team'], "
        "[class*='xi-container'], [class*='team-xi']"
    )
    sections = soup.select(section_selectors)
    team_buckets = []
    for sec in sections:
        # Skip bench / substitute sections so only the 11 playing players appear
        sec_text_low = sec.get_text(" ", strip=True)[:80].lower()
        if any(skip in sec_text_low for skip in ("bench", "substitute", "unused", "not playing")):
            continue
        cards = sec.select(
            ".playingxi-card, .playingxi-card-row, .squad-player, .player-card, "
            "[class*='player-card'], [class*='xi-card'], .team-player, li[class*='player']"
        )
        if len(cards) < 5:
            continue
        players = []
        seen = set()
        for card in cards:
            nm_el = card.select_one(".player-name, .p-name, .pl-name, .name, a")
            if not nm_el:
                continue
            raw_nm_txt = nm_el.get_text(" ", strip=True)
            card_txt = card.get_text(" ", strip=True)
            nm = clean_player_name(raw_nm_txt)
            if not is_valid_player_name(nm) or nm in seen:
                continue
            seen.add(nm)
            is_cap = bool(re.search(r"\(\s*c\s*(?:&\s*wk)?\s*\)|\bcaptain\b", f"{raw_nm_txt} {card_txt}", re.I))
            is_wk = bool(re.search(r"\(\s*(?:c\s*&\s*)?wk\s*\)|\bwicket\s*keeper\b|\bkeeper\b", f"{raw_nm_txt} {card_txt}", re.I))
            role_el = card.select_one(".player-role, .role, .p-role, [class*='role']")
            role = infer_role(role_el.get_text(" ", strip=True) if role_el else card_txt)
            if is_wk and role == "BAT":
                role = "WK"
            purl = extract_img_from_container(card, allow_team=False) or match_photo_for_name(nm, photos)
            if purl:
                photos[nm] = purl
            href_el = card.select_one("a[href]") or (nm_el if nm_el.name == "a" else None)
            prof_url = abs_profile_url(href_el.get("href")) if href_el else ""
            if prof_url:
                MATCH_CACHE["player_profile_urls"][nm] = prof_url
            players.append({
                "name": nm, "role": role, "photoUrl": purl, "profileUrl": prof_url,
                "isCaptain": is_cap, "isWk": is_wk,
            })
        if players:
            players.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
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
        raw_nm_txt = nm_el.get_text(" ", strip=True)
        card_txt = card.get_text(" ", strip=True)
        nm = clean_player_name(raw_nm_txt)
        if not is_valid_player_name(nm) or nm in seen:
            continue
        seen.add(nm)
        is_cap = bool(re.search(r"\(\s*c\s*(?:&\s*wk)?\s*\)|\bcaptain\b", f"{raw_nm_txt} {card_txt}", re.I))
        is_wk = bool(re.search(r"\(\s*(?:c\s*&\s*)?wk\s*\)|\bwicket\s*keeper\b|\bkeeper\b", f"{raw_nm_txt} {card_txt}", re.I))
        role_el = card.select_one(".player-role, .role, .p-role, [class*='role']")
        role = infer_role(role_el.get_text(" ", strip=True) if role_el else card_txt)
        if is_wk and role == "BAT":
            role = "WK"
        purl = extract_img_from_container(card, allow_team=False) or match_photo_for_name(nm, photos)
        if purl:
            photos[nm] = purl
        href_el = card.select_one("a[href]") or (nm_el if nm_el.name == "a" else None)
        prof_url = abs_profile_url(href_el.get("href")) if href_el else ""
        if prof_url:
            MATCH_CACHE["player_profile_urls"][nm] = prof_url
        flat_players.append({
            "name": nm, "role": role, "photoUrl": purl, "profileUrl": prof_url,
            "isCaptain": is_cap, "isWk": is_wk,
        })
        if len(flat_players) >= 22:
            break

    if len(flat_players) >= 11:
        flat_players_1 = flat_players[:11]
        flat_players_1.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
        team_xi[t1_key] = flat_players_1
        if len(flat_players) > 11:
            flat_players_2 = flat_players[11:22]
            flat_players_2.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
            team_xi[t2_key] = flat_players_2
        return team_xi

    # Method 3: Robust profile-link harvesting (works even when CREX changes Angular CSS class names)
    link_players = []
    seen_links = set()
    for a_el in soup.select('a[href*="/player-profile/"], a[href*="/players/"], a[href*="/player/"]'):
        parent = a_el.parent
        # Walk up 2 levels to find a card container with role & photo
        card = a_el
        for _ in range(3):
            if parent and parent.name not in ("body", "html", "main"):
                p_txt = parent.get_text(" ", strip=True)
                if len(p_txt) <= 140:
                    card = parent
                parent = parent.parent
        card_txt = card.get_text(" ", strip=True)
        low_txt = card_txt.lower()
        if any(skip in low_txt for skip in ("bench", "substitute", "unused", "not playing")):
            continue
        raw_nm_txt = a_el.get_text(" ", strip=True)
        nm = clean_player_name(raw_nm_txt)
        if not is_valid_player_name(nm) or nm in seen_links:
            continue
        seen_links.add(nm)
        is_cap = bool(re.search(r"\(\s*c\s*(?:&\s*wk)?\s*\)|\bcaptain\b|\b\(c\)\b", f"{raw_nm_txt} {card_txt}", re.I))
        is_wk = bool(re.search(r"\(\s*(?:c\s*&\s*)?wk\s*\)|\bwicket\s*keeper\b|\bkeeper\b", f"{raw_nm_txt} {card_txt}", re.I))
        role = infer_role(card_txt)
        if is_wk and role == "BAT":
            role = "WK"
        purl = extract_img_from_container(card, allow_team=False) or match_photo_for_name(nm, photos)
        if purl:
            photos[nm] = purl
        prof_url = abs_profile_url(a_el.get("href"))
        if prof_url:
            MATCH_CACHE["player_profile_urls"][nm] = prof_url
        link_players.append({
            "name": nm, "role": role, "photoUrl": purl, "profileUrl": prof_url,
            "isCaptain": is_cap, "isWk": is_wk,
        })
        if len(link_players) >= 22:
            break

    if len(link_players) >= 7:
        g1 = link_players[:11]
        g1.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
        team_xi[t1_key] = g1
        if len(link_players) > 11:
            g2 = link_players[11:22]
            g2.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
            team_xi[t2_key] = g2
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
        for suffix in ("/info", "/squads", "/scorecard"):
            candidates.append(urlunsplit((parts.scheme, parts.netloc, stem + suffix, "", "")))
    else:
        candidates.append(urlunsplit((parts.scheme, parts.netloc, path + "/info", "", "")))
    return candidates



def extract_team_logos_from_soup(soup, t1_abbr, t2_abbr):
    """Harvest team flag/logo URLs by alt/abbr matching and DOM selectors."""
    found = {}
    t1_u = (t1_abbr or "").upper()
    t2_u = (t2_abbr or "").upper()

    bad_logo_parts = ("player", "cricketvectors", "thumb", "video", "news", "banner", "stadium", "ground", "highlight", "poster", "article")
    # First pass: match alt text against team abbreviations
    for img in soup.select("img"):
        src = extract_img_from_tag(img, allow_team=True)
        if not src or any(b in src.lower() for b in bad_logo_parts):
            continue
        alt = (img.get("alt") or "").upper()
        cls = " ".join(img.get("class") or []).upper()
        low = src.lower()
        is_logoish = any(k in low or k in cls.lower() for k in ("flag", "team", "logo", "crest", "nation", "emblem"))
        if t1_u and len(t1_u) >= 2 and (t1_u in alt.split() or alt.strip() == t1_u) and "team1" not in found:
            found["team1"] = src
            found[t1_u] = src
        elif t2_u and len(t2_u) >= 2 and (t2_u in alt.split() or alt.strip() == t2_u) and "team2" not in found:
            found["team2"] = src
            found[t2_u] = src
        elif is_logoish:
            if "team1" not in found and src != found.get("team2"):
                found["team1"] = src
            elif "team2" not in found and src != found.get("team1"):
                found["team2"] = src

    # Second pass: broad logo selectors
    ordered = []
    for img in soup.select(
        ".team-logo img, .team-flag img, .live-score-card img, "
        "img[class*='team'], img[class*='flag'], img[alt*='flag' i], "
        "img[src*='team' i], img[src*='flag' i]"
    ):
        src = extract_img_from_tag(img, allow_team=True)
        if src and src not in ordered and "player" not in src.lower():
            ordered.append(src)
        if len(ordered) >= 2:
            break
    if "team1" not in found and len(ordered) >= 1:
        found["team1"] = ordered[0]
    if "team2" not in found and len(ordered) >= 2:
        found["team2"] = ordered[1]
    return found


def extract_scorecard_from_soup(soup):
    """Extract batting and bowling tables from either <table> or div-based CREX scorecard DOM."""
    bat_rows = []
    bowl_rows = []
    seen_bat = set()
    seen_bowl = set()

    # Pass 1: Standard HTML <table> rows
    for tr in soup.select("table tr"):
        tds = [re.sub(r"\s+", " ", td.get_text(" ", strip=True)) for td in tr.select("td")]
        if len(tds) < 3:
            continue
        raw_name = clean_player_name(tds[0])
        if not is_valid_player_name(raw_name):
            continue
        # Bowling table row: Name | O | M | R | W | ER
        if len(tds) >= 5 and re.fullmatch(r"\d+(?:\.\d+)?", tds[1] or "") and re.fullmatch(r"\d+", tds[2] or ""):
            if raw_name not in seen_bowl:
                seen_bowl.add(raw_name)
                bowl_rows.append([
                    raw_name, tds[1], tds[2], tds[3], tds[4],
                    tds[5] if len(tds) > 5 and tds[5] else "--"
                ])
        # Batting table row: Name | Dismissal | R | B | ...  OR  Name | R (B) | ...
        elif "BATTER" not in raw_name and "BOWLER" not in raw_name:
            if len(tds) >= 4 and re.fullmatch(r"\d+", tds[2] or "") and re.fullmatch(r"\d+", tds[3] or ""):
                dismissal = tds[1] or ""
                is_no = "not out" in dismissal.lower() or "batting" in dismissal.lower() or dismissal.strip() == ""
                rb = f"{tds[2]} ({tds[3]})"
                if raw_name not in seen_bat:
                    seen_bat.add(raw_name)
                    bat_rows.append([raw_name, "NOT OUT" if is_no else dismissal, "", rb, is_no])
            elif re.search(r"\d+", tds[2] or ""):
                dismissal = tds[1] or ""
                is_no = "not out" in dismissal.lower() or "batting" in dismissal.lower()
                if raw_name not in seen_bat:
                    seen_bat.add(raw_name)
                    bat_rows.append([raw_name, "NOT OUT" if is_no else dismissal, "", tds[2], is_no])

    # Pass 2: Div-based CREX scorecard rows fallback
    if not bat_rows or not bowl_rows:
        for row in soup.select(
            ".scorecard-table .row, .batter-row, .bowler-row, "
            "[class*='scorecard'] [class*='row'], [class*='batting'] [class*='player-row']"
        ):
            txt = re.sub(r"\s+", " ", row.get_text(" ", strip=True))
            nm_el = row.select_one(".player-name, .p-name, .name, a")
            if not nm_el:
                continue
            nm = clean_player_name(nm_el.get_text(" ", strip=True))
            if not is_valid_player_name(nm):
                continue
            # Check bowling pattern: "Name 4.0 0 28 2 7.00"
            bm = re.search(r"\b(\d+\.?\d*)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+\.?\d*)\b", txt)
            if bm and nm not in seen_bowl and len(bowl_rows) < 10 and ("ECO" in txt.upper() or float(bm.group(1)) <= 60):
                seen_bowl.add(nm)
                bowl_rows.append([nm, bm.group(1), bm.group(2), bm.group(3), bm.group(4), bm.group(5)])
                continue
            # Check batting pattern: "Name 45 (32)" or "not out 45 (32)"
            batm = re.search(r"(\d{1,3})\s*\((\d{1,3})\)", txt)
            if batm and nm not in seen_bat and len(bat_rows) < 11:
                seen_bat.add(nm)
                is_no = "not out" in txt.lower() or "*" in nm_el.get_text(" ", strip=True)
                bat_rows.append([nm, "NOT OUT" if is_no else "OUT", "", f"{batm.group(1)} ({batm.group(2)})", is_no])

    return bat_rows[:11], bowl_rows[:10]


def extract_live_bowler(soup, bat_names, photos, active_overs_text=""):
    """Extract the CURRENT live bowler using CREX partnership 3rd card, bowler selectors, and scorecard fallback."""
    active_ball_frac = None
    if active_overs_text and "." in str(active_overs_text):
        active_ball_frac = str(active_overs_text).split(".")[-1]

    candidates = []

    def consider_card(el, base_score=10):
        raw_txt = re.sub(r"\s+", " ", el.get_text(" ", strip=True))
        if not raw_txt or len(raw_txt) > 220:
            return
        # Find best player name inside the card
        nm = ""
        for nel in el.select(".bowler-name, .batsmen-name, .player-name, .p-name, .pl-name, .name, a, span"):
            cand = clean_player_name(nel.get_text(" ", strip=True))
            if not is_valid_player_name(cand) or cand in bat_names or len(cand.split()) > 4:
                continue
            if any(x in cand for x in ("ECON", "BOWL", "OVER", "RUN", "WICKET", "CRR", "RRR", "PSHIP", "TARGET")):
                continue
            nm = cand
            break
        if not nm:
            return
        fig = parse_bowl_figure(raw_txt)
        if not fig:
            return
        w, r, ov = fig
        balls = overs_to_balls(ov)
        if balls <= 0 or balls > 360:
            return
        purl = extract_img_from_container(el, allow_team=False) or match_photo_for_name(nm, photos)
        if purl:
            photos[nm] = purl
        b_frac = ov.split(".")[-1] if "." in ov else "0"
        score = base_score
        if active_ball_frac and active_ball_frac != "0" and b_frac == active_ball_frac:
            score += 60
        elif active_ball_frac == "0" and b_frac == "0":
            score += 20
        candidates.append((score, {
            "name": nm, "wickets": w, "runs": r, "balls": balls, "oversText": ov,
            "eco": f"{(r / (balls / 6)):.2f}" if balls > 0 else "0.00", "photoUrl": purl,
        }))

    # Strategy 1: dedicated CREX bowler cards + 3rd card inside .batsmen-partnership!
    for el in soup.select(".bowler-info-wrapper, .live-bowler-row, .current-bowler, [class*='bowler-info'], [class*='bowler-card'], [class*='bowler-wrapper']"):
        consider_card(el, base_score=30)

    # CREX often renders the active bowler as the 3rd wrapper alongside the 2 live batsmen
    for el in soup.select(".batsmen-partnership .batsmen-info-wrapper, .batsmen-partnership > div, .batsmen-info-wrapper, .live-player-card"):
        consider_card(el, base_score=20)

    # Strategy 2: any compact block with class containing 'bowler'
    if not candidates:
        for el in soup.select("[class*='bowler']"):
            consider_card(el, base_score=10)

    if candidates:
        candidates.sort(key=lambda x: x[0], reverse=True)
        return candidates[0][1]

    # Strategy 3: fallback to cached Scorecard bowling table
    if MATCH_CACHE.get("bowling_rows"):
        best_row = None
        if active_ball_frac and active_ball_frac != "0":
            for row in MATCH_CACHE["bowling_rows"]:
                ov = str(row[1] or "0.0")
                if "." in ov and ov.split(".")[-1] == active_ball_frac:
                    best_row = row
                    break
        if not best_row:
            best_row = MATCH_CACHE["bowling_rows"][-1]
        if best_row:
            nm = clean_player_name(best_row[0])
            if is_valid_player_name(nm) and nm not in bat_names:
                ov = str(best_row[1] or "0.0")
                try:
                    r = int(re.sub(r"[^\d]", "", str(best_row[3] or "0")) or 0)
                except Exception:
                    r = 0
                try:
                    w = int(re.sub(r"[^\d]", "", str(best_row[4] or "0")) or 0)
                except Exception:
                    w = 0
                eco = str(best_row[5] or "0.00")
                balls = overs_to_balls(ov)
                if eco in ("--", "") and balls > 0:
                    eco = f"{(r / (balls / 6)):.2f}"
                purl = match_photo_for_name(nm, photos)
                return {
                    "name": nm, "wickets": w, "runs": r, "balls": balls, "oversText": ov,
                    "eco": eco, "photoUrl": purl,
                }
    return None


def update_run_graph(team_key, runs, overs_text, current_over_runs=None):
    """Track exact runs scored in each single over (Ov 1, Ov 2, ...) for Manhattan & Worm comparison."""
    try:
        parts = str(overs_text).split(".")
        ov_whole = int(parts[0])
        ov_ball = int(parts[1]) if len(parts) > 1 else 0
    except Exception:
        return
    if ov_whole == 0 and ov_ball == 0 and runs <= 0:
        return

    # 0.1..0.5 -> Over 1 (in progress); 1.0 -> Over 1 (complete); 7.5 -> Over 8 (in progress)
    ov_num = ov_whole if ov_ball == 0 else (ov_whole + 1)
    if ov_num <= 0:
        ov_num = 1

    arr = RUN_GRAPH_HISTORY[f"{team_key}_overs"]
    last_ov_key = f"last_{'t1' if team_key == 'team1' else 't2'}_ov"
    last_r_key = f"last_{'t1' if team_key == 'team1' else 't2'}_runs"
    prev_ov = RUN_GRAPH_HISTORY[last_ov_key]
    prev_r = RUN_GRAPH_HISTORY[last_r_key]

    # First snapshot mid-match: spread prior completed overs smoothly instead of dumping all runs into 1 bar
    if prev_ov < 0:
        if ov_num > 1:
            curr_ov_r = current_over_runs if (current_over_runs is not None and 0 <= current_over_runs <= runs) else round(runs / ov_num)
            completed_runs = max(0, runs - curr_ov_r)
            completed_ovs = ov_num - 1
            base = completed_runs // completed_ovs
            rem = completed_runs % completed_ovs
            running_cum = 0
            for k in range(1, completed_ovs + 1):
                r_k = base + (1 if k <= rem else 0)
                running_cum += r_k
                arr.append({"over": k, "runs": r_k, "cum": running_cum})
            arr.append({"over": ov_num, "runs": runs - running_cum, "cum": runs})
        else:
            arr.append({"over": 1, "runs": runs, "cum": runs})
        RUN_GRAPH_HISTORY[last_ov_key] = ov_num
        RUN_GRAPH_HISTORY[last_r_key] = runs
    elif ov_num > prev_ov:
        # Close out previous over accurately if needed, then add new over(s)
        diff = max(0, runs - prev_r)
        gap = ov_num - prev_ov
        if gap > 1:
            base = diff // gap
            rem = diff % gap
            running_cum = prev_r
            for idx, k in enumerate(range(prev_ov + 1, ov_num + 1)):
                r_k = base + (1 if idx < rem else 0)
                running_cum += r_k
                arr.append({"over": k, "runs": r_k, "cum": running_cum})
        else:
            arr.append({"over": ov_num, "runs": diff, "cum": runs})
        RUN_GRAPH_HISTORY[last_ov_key] = ov_num
        RUN_GRAPH_HISTORY[last_r_key] = runs
    elif ov_num == prev_ov and arr:
        arr[-1]["cum"] = runs
        prev_cum = arr[-2]["cum"] if len(arr) >= 2 else 0
        if current_over_runs is not None and ov_ball > 0 and current_over_runs >= 0:
            arr[-1]["runs"] = current_over_runs
        else:
            arr[-1]["runs"] = max(0, runs - prev_cum)
        RUN_GRAPH_HISTORY[last_r_key] = runs

    if len(arr) > 50:
        del arr[:-50]



def extract_team_scores_by_abbr(soup, text_all, t1_abbr, t2_abbr):
    """Map scores directly to team abbreviations from DOM containers or text."""
    scores_by_team = {}
    abbrs = [a for a in (t1_abbr, t2_abbr) if a and len(a) >= 2]
    if not abbrs:
        return scores_by_team

    # Pass 1: score card blocks containing exactly one team abbr and one score
    for card in soup.select(
        ".live-score-card, .team-score-card, .score-card, .innings-score, "
        ".team-innings, .team-row, .team-header, [class*='team-score'], [class*='score-wrapper']"
    ):
        txt = re.sub(r"\s+", " ", card.get_text(" ", strip=True)).upper()
        if not txt or len(txt) > 160:
            continue
        matched = [a for a in abbrs if re.search(rf"\b{re.escape(a)}\b", txt)]
        if len(matched) == 1:
            parsed = parse_score_tuple(txt)
            if parsed and matched[0] not in scores_by_team:
                scores_by_team[matched[0]] = parsed

    # Pass 2: regex on full top text e.g. "IND 158-5 (14.0)" or "SL 118/3 (7.5)"
    top_text = text_all[:2500].upper()
    for a in abbrs:
        if a in scores_by_team:
            continue
        m = re.search(
            rf"\b{re.escape(a)}\b\s+(\d{{1,3}})\s*[-/]\s*(\d{{1,2}})\s*\(?([\d.]+)?\)?",
            top_text,
        )
        if m:
            scores_by_team[a] = (int(m.group(1)), int(m.group(2)), m.group(3) or "0.0")

    return scores_by_team


def detect_chasing_team(text_all, status_text, t1_abbr, t2_abbr, t1_name="", t2_name=""):
    """Detect the chasing (2nd innings batting) team abbreviation.
    Handles full team names (e.g. 'INDIA WON BY 17 RUNS') as well as abbreviations ('IND', 'SL').
    """
    combined = f"{status_text} {text_all[:2200]}".upper()

    def _resolve(raw):
        r = re.sub(r"[^A-Z0-9\s]", " ", (raw or "").upper()).strip()
        r = re.sub(r"\s+", " ", r)
        if not r:
            return ""
        if r in (t1_abbr, t2_abbr):
            return r
        abbr = KNOWN_TEAM_ABBR.get(r, "")
        if abbr in (t1_abbr, t2_abbr):
            return abbr
        for full_nm, ab in KNOWN_TEAM_ABBR.items():
            if ab in (t1_abbr, t2_abbr) and len(full_nm) >= 4 and r.endswith(full_nm):
                return ab
        if t1_name and (r == t1_name.upper() or r.endswith(t1_name.upper())):
            return t1_abbr
        if t2_name and (r == t2_name.upper() or r.endswith(t2_name.upper())):
            return t2_abbr
        return ""

    # 1. "<TEAM> NEED(S)/REQUIRE(S) X RUN(S)" -> that team is chasing
    m = re.search(r"\b([A-Z][A-Z\s]{1,22}?)\s+(?:NEED|NEEDS|REQUIRE|REQUIRES)\s+\d{1,3}\s+RUNS?", combined)
    if m:
        res = _resolve(m.group(1))
        if res:
            return res

    # 2. "<TEAM> WON BY X WKT(S)/WICKET(S)" -> chasing team won
    m2 = re.search(r"\b([A-Z][A-Z\s]{1,22}?)\s+WON\s+BY\s+\d{1,2}\s+(?:WKTS?|WICKETS?)\b", combined)
    if m2:
        res = _resolve(m2.group(1))
        if res:
            return res

    # 3. "<TEAM> WON BY X RUN(S)" -> defending team (1st innings / bowling) won, so OTHER team chased
    m3 = re.search(r"\b([A-Z][A-Z\s]{1,22}?)\s+WON\s+BY\s+\d{1,3}\s+RUNS?\b", combined)
    if m3 and t1_abbr and t2_abbr:
        winner = _resolve(m3.group(1))
        if winner == t1_abbr:
            return t2_abbr
        if winner == t2_abbr:
            return t1_abbr

    return ""



def detect_match_format(url, soup, text_all):
    """Detect match format: T20, ODI, or TEST from URL, title, and page text."""
    title_txt = ""
    if soup.title and soup.title.string:
        title_txt += " " + soup.title.string
    og = soup.select_one('meta[property="og:title"]')
    if og and og.get("content"):
        title_txt += " " + og.get("content")
    h_txt = " ".join(el.get_text(" ", strip=True) for el in soup.select("h1, .match-name, .match-title, .series-name")[:4])
    combined = f"{url} {title_txt} {h_txt} {text_all[:1200]}".lower()

    if re.search(r"\b(t20i|t20|twenty20|ipl|bbl|psl|cpl|sa20|ilt20|bpl|mlc|hundred|100-ball|20\s*ov)\b", combined):
        return "T20"
    if re.search(r"\b(odi|one[- ]day|50\s*ov|champions\s+trophy|list\s+a)\b", combined):
        return "ODI"
    if re.search(r"\b(test|wtc|ranji|sheffield|county\s+championship|day\s*[1-5]|stumps|lunch|tea\s+break|first-class)\b", combined):
        return "TEST"
    # Fallback based on overs seen (e.g. > 50 overs -> TEST, > 20 overs -> ODI)
    ovs = [int(m.group(1)) for m in re.finditer(r"\b(\d{1,3})\.\d\s*(?:ov|overs)?\b", text_all[:1800], re.I)]
    if ovs:
        mx = max(ovs)
        if mx > 50:
            return "TEST"
        if mx > 20:
            return "ODI"
    return MATCH_CACHE.get("match_format") or "T20"


def abs_profile_url(href):
    if not href:
        return ""
    href = str(href).strip()
    if href.startswith("http"):
        return href
    if href.startswith("/"):
        return "https://crex.live" + href
    return ""



def extract_match_info_panels(soup, t1_abbr, t2_abbr):
    """Best-effort parser for Venue/Pitch Report, Head-to-Head, Team Form, Points Table & Team Comparison from CREX."""
    txt = re.sub(r"\s+", " ", soup.get_text(" ", strip=True))
    # Venue name
    v_el = soup.select_one(".venue-name, .stadium-name, .match-venue, [class*='venue'] .name, [class*='venue-title']")
    if v_el:
        vn = re.sub(r"\s+", " ", v_el.get_text(" ", strip=True)).strip()
        if 3 <= len(vn) <= 90:
            MATCH_CACHE["venue_name"] = vn.upper()

    # Pitch Report / Venue Stats
    pr = dict(MATCH_CACHE.get("pitch_report") or {})
    m_avg1 = re.search(r"avg\s*1st\s*(?:inn|innings)?[^\d]{0,12}(\d{2,3})", txt, re.I)
    m_avg2 = re.search(r"avg\s*2nd\s*(?:inn|innings)?[^\d]{0,12}(\d{2,3})", txt, re.I)
    m_hi   = re.search(r"highest\s*total[^\d]{0,12}(\d{2,3}\s*[-/]\s*\d{1,2})", txt, re.I)
    m_lo   = re.search(r"lowest\s*total[^\d]{0,12}(\d{2,3}\s*[-/]\s*\d{1,2})", txt, re.I)
    m_ch   = re.search(r"highest\s*chased[^\d]{0,12}(\d{2,3}\s*[-/]\s*\d{1,2})", txt, re.I)
    m_bf   = re.search(r"win\s*bat\s*first[^\d]{0,12}(\d{1,3})\s*%", txt, re.I)
    m_bwf  = re.search(r"win\s*bowl\s*first[^\d]{0,12}(\d{1,3})\s*%", txt, re.I)
    m_pace = re.search(r"pace[^\d]{0,12}(\d{1,3})\s*(?:wkts?|wickets?)", txt, re.I)
    m_spin = re.search(r"spin[^\d]{0,12}(\d{1,3})\s*(?:wkts?|wickets?)", txt, re.I)
    m_mat  = re.search(r"(\d{1,3})\s*matches\s*(?:played|analyzed)?", txt, re.I)
    if m_avg1: pr["avg1st"] = m_avg1.group(1)
    if m_avg2: pr["avg2nd"] = m_avg2.group(1)
    if m_hi:   pr["highestTotal"] = m_hi.group(1).replace(" ", "")
    if m_lo:   pr["lowestTotal"] = m_lo.group(1).replace(" ", "")
    if m_ch:   pr["highestChased"] = m_ch.group(1).replace(" ", "")
    if m_bf:   pr["winBatFirstPct"] = m_bf.group(1)
    if m_bwf:  pr["winBowlFirstPct"] = m_bwf.group(1)
    if m_mat:  pr["matches"] = m_mat.group(1)
    if m_pace and m_spin:
        pw, sw = int(m_pace.group(1)), int(m_spin.group(1))
        tot = pw + sw
        pr["paceWkts"], pr["spinWkts"] = str(pw), str(sw)
        if tot > 0:
            pr["pacePct"] = str(round(pw * 100 / tot))
            pr["spinPct"] = str(100 - int(pr["pacePct"]))
    if pr:
        MATCH_CACHE["pitch_report"] = pr

    # Team Form (W/L badges)
    form_rows = []
    for row in soup.select(".team-form, .form-row, [class*='team-form']"):
        badges = [
            b.get_text(strip=True).upper()
            for b in row.select("span, div, li")
            if b.get_text(strip=True).upper() in ("W", "L", "D", "T", "N", "NR")
        ]
        if 3 <= len(badges) <= 7:
            form_rows.append(badges[:5])
    if len(form_rows) >= 1:
        MATCH_CACHE["team_form"]["team1"] = form_rows[0]
    if len(form_rows) >= 2:
        MATCH_CACHE["team_form"]["team2"] = form_rows[1]

    # Head to Head (wins tally + recent match rows)
    h2h_wins_m = re.search(r"(?:head\s*to\s*head|h2h)[^\d]{0,40}(\d{1,3})\s*[-–]\s*(\d{1,3})", txt, re.I)
    if h2h_wins_m:
        MATCH_CACHE["head_to_head"]["t1Wins"] = int(h2h_wins_m.group(1))
        MATCH_CACHE["head_to_head"]["t2Wins"] = int(h2h_wins_m.group(2))
    h2h_rows = []
    for card in soup.select(".h2h-row, .head-to-head-row, .past-match-card, [class*='h2h'] [class*='match'], [class*='head-to-head'] [class*='row']"):
        ct = re.sub(r"\s+", " ", card.get_text(" ", strip=True))
        scores = re.findall(r"\d{1,3}\s*[-/]\s*\d{1,2}(?:\s*\(?[\d.]+\)?)?", ct)
        if len(scores) >= 2:
            wm = re.search(rf"\b({re.escape(t1_abbr or 'T1')}|{re.escape(t2_abbr or 'T2')})\s*WON\b", ct, re.I)
            h2h_rows.append({
                "t1Score": scores[0],
                "t2Score": scores[1],
                "winner": (wm.group(1).upper() + " WON") if wm else "",
                "title": ct[:64].upper(),
            })
        if len(h2h_rows) >= 10:
            break
    if h2h_rows:
        MATCH_CACHE["head_to_head"]["matches"] = h2h_rows

    # Team Comparison (Overall & On Venue metrics)
    def _parse_cmp_pair(pattern):
        m = re.search(pattern, txt, re.I)
        if m:
            return [m.group(1).strip(), m.group(2).strip()]
        return None

    cmp_overall = dict((MATCH_CACHE.get("team_comparison") or {}).get("overall") or {
        "played": ["--", "--"], "winPct": ["--", "--"], "avg": ["--", "--"], "high": ["--", "--"], "low": ["--", "--"]
    })
    for key, pat in [
        ("played", r"(\d{1,3})\s*matches?\s*played\s*(\d{1,3})"),
        ("winPct", r"(\d{1,3}\s*%)\s*win\s*(?:%|rate)?\s*(\d{1,3}\s*%)"),
        ("avg", r"(\d{2,3})\s*avg\s*score\s*(\d{2,3})"),
        ("high", r"(\d{2,3})\s*highest\s*score\s*(\d{2,3})"),
        ("low", r"(\d{2,3})\s*lowest\s*score\s*(\d{2,3})"),
    ]:
        pair = _parse_cmp_pair(pat)
        if pair:
            cmp_overall[key] = pair
    MATCH_CACHE["team_comparison"]["overall"] = cmp_overall
    if "onVenue" not in MATCH_CACHE["team_comparison"]:
        MATCH_CACHE["team_comparison"]["onVenue"] = {
            "played": ["--", "--"], "winPct": ["--", "--"], "avg": ["--", "--"], "high": ["--", "--"], "low": ["--", "--"]
        }

    # Points table rows if present
    pt_rows = []
    for tr in soup.select("table tr"):
        tds = [re.sub(r"\s+", " ", td.get_text(" ", strip=True)) for td in tr.select("td")]
        if len(tds) >= 6 and re.fullmatch(r"\d{1,2}", tds[0]):
            pt_rows.append([
                tds[0], tds[1].upper()[:14], "", tds[2], tds[3], tds[4],
                tds[5] if len(tds) > 5 else "0",
                tds[6] if len(tds) > 6 else "--",
                tds[7] if len(tds) > 7 else "--",
                (t1_abbr and t1_abbr in tds[1].upper()) or (t2_abbr and t2_abbr in tds[1].upper()),
            ])
    if pt_rows:
        MATCH_CACHE["points_table"] = pt_rows[:12]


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

    # Detect match format (T20 / ODI / TEST) and save it
    m_fmt = detect_match_format(url or CONFIG["crex_url"], soup, text_all)
    if m_fmt:
        MATCH_CACHE["match_format"] = m_fmt
    data["matchFormat"] = MATCH_CACHE.get("match_format") or "T20"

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

    # 2. Extract Unique Team Scores + Lock 1st Innings Team (LEFT) vs 2nd Innings Team (RIGHT)
    t1_abbr = data["team1"].get("abbr") or ""
    t2_abbr = data["team2"].get("abbr") or ""
    t1_name = data["team1"].get("name") or ""
    t2_name = data["team2"].get("name") or ""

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

    # Check status text early to accurately detect 2nd innings chase ("SL NEED 102 RUNS IN 36 BALLS")
    early_status = []
    for el in soup.select(".result-box, .final-result, .match-status, .toss-text, .need-text, .match-info"):
        st = re.sub(r"\s+", " ", el.get_text(" ", strip=True))
        if st and st.upper() not in JUNK_WORDS and len(st) >= 4:
            early_status.append(st)
    early_status_text = " | ".join(early_status)

    target_val = ""
    tm = re.search(r"TARGET[:\s]+(\d{1,3})", f"{early_status_text} {text_all[:2500]}", re.I)
    if tm:
        target_val = tm.group(1)
    elif len(found_scores) >= 1:
        nm = re.search(r"need\s+(\d{1,3})\s+runs?", f"{early_status_text} {text_all[:2500]}", re.I)
        if nm:
            target_val = str(found_scores[0][0] + int(nm.group(1)))
    if target_val:
        MATCH_CACHE["target"] = target_val
    data["target"] = target_val or MATCH_CACHE.get("target", "")

    scores_by_abbr = extract_team_scores_by_abbr(soup, text_all, t1_abbr, t2_abbr)
    chasing_abbr = detect_chasing_team(text_all, early_status_text, t1_abbr, t2_abbr, t1_name, t2_name)

    is_second_innings = bool(
        chasing_abbr
        or data["target"]
        or len(found_scores) >= 2
        or MATCH_CACHE.get("innings") == 2
    )

    # Lock team order on first sighting (or correct it if chasing team is detected!)
    if chasing_abbr and t1_abbr and t2_abbr:
        defending_abbr = t1_abbr if t1_abbr != chasing_abbr else t2_abbr
        if MATCH_CACHE.get("first_innings_team") != defending_abbr:
            MATCH_CACHE["first_innings_team"] = defending_abbr
            MATCH_CACHE["second_innings_team"] = chasing_abbr
            MATCH_CACHE["first_innings_name"] = t1_name if t1_abbr == defending_abbr else t2_name
            MATCH_CACHE["second_innings_name"] = t1_name if t1_abbr == chasing_abbr else t2_name
            MATCH_CACHE["first_innings_score"] = None
            MATCH_CACHE["second_innings_score"] = None
    elif not MATCH_CACHE.get("first_innings_team") and t1_abbr and t2_abbr:
        MATCH_CACHE["first_innings_team"] = t1_abbr
        MATCH_CACHE["first_innings_name"] = t1_name
        MATCH_CACHE["second_innings_team"] = t2_abbr
        MATCH_CACHE["second_innings_name"] = t2_name

    left_abbr = MATCH_CACHE.get("first_innings_team") or t1_abbr
    left_name = MATCH_CACHE.get("first_innings_name") or t1_name
    right_abbr = MATCH_CACHE.get("second_innings_team") or t2_abbr
    right_name = MATCH_CACHE.get("second_innings_name") or t2_name

    # Force team1 = 1st innings team (LEFT), team2 = 2nd innings / chasing team (RIGHT)
    if left_abbr:
        data["team1"]["abbr"] = left_abbr
        data["team1"]["name"] = left_name
        data["team1"]["short"] = left_name[:10]
    if right_abbr:
        data["team2"]["abbr"] = right_abbr
        data["team2"]["name"] = right_name
        data["team2"]["short"] = right_name[:10]

    def _to_score_dict(parsed_tuple):
        r, w, ov = parsed_tuple
        return {"runs": r, "wickets": w, "oversText": ov, "balls": overs_to_balls(ov)}

    if not is_second_innings:
        # 1st Innings: LEFT (team1) updates live & gets cached; RIGHT (team2) shows YET TO BAT
        MATCH_CACHE["innings"] = 1
        data["innings"] = 1
        data["battingTeam"] = left_abbr
        data["bowlingTeam"] = right_abbr
        MATCH_CACHE["batting_team"] = left_abbr
        MATCH_CACHE["bowling_team"] = right_abbr

        t1_parsed = scores_by_abbr.get(left_abbr) or (found_scores[0] if found_scores else None)
        if t1_parsed:
            sd = _to_score_dict(t1_parsed)
            MATCH_CACHE["first_innings_score"] = sd
            data["team1"].update(sd)
            data["team1"]["displayScore"] = f"{sd['runs']}-{sd['wickets']}"
            data["team1"]["displayOv"] = f"({sd['oversText']})"
            update_run_graph("team1", sd["runs"], sd["oversText"])
        data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"], data["team2"]["balls"] = 0, 0, "0.0", 0
        data["team2"]["displayScore"] = "YET TO BAT"
        data["team2"]["displayOv"] = ""
    else:
        # 2nd Innings: LEFT (team1) keeps the 1st innings score LOCKED;
        # RIGHT (team2 / chasing team) UPDATES LIVE!
        MATCH_CACHE["innings"] = 2
        data["innings"] = 2
        data["battingTeam"] = right_abbr
        data["bowlingTeam"] = left_abbr
        MATCH_CACHE["batting_team"] = right_abbr
        MATCH_CACHE["bowling_team"] = left_abbr

        left_score_tuple = scores_by_abbr.get(left_abbr)
        right_score_tuple = scores_by_abbr.get(right_abbr)

        # If DOM didn't label scores by abbr, handle CREX's common ordering:
        # - With 2 scores: higher score/target-matching or earlier score goes to left if cached, else index 0 = chasing live
        # - With 1 score during a chase: that live score belongs to RIGHT (chasing team)!
        if not left_score_tuple and not right_score_tuple:
            if len(found_scores) == 1:
                right_score_tuple = found_scores[0]
            elif len(found_scores) >= 2:
                # If target is known, the innings whose runs == target-1 is the 1st innings (LEFT)
                tgt_int = int(data["target"]) if str(data["target"]).isdigit() else 0
                if tgt_int > 0 and found_scores[0][0] == tgt_int - 1:
                    left_score_tuple, right_score_tuple = found_scores[0], found_scores[1]
                elif tgt_int > 0 and found_scores[1][0] == tgt_int - 1:
                    left_score_tuple, right_score_tuple = found_scores[1], found_scores[0]
                elif t1_abbr == right_abbr:
                    # CREX listed chasing team first
                    right_score_tuple, left_score_tuple = found_scores[0], found_scores[1]
                else:
                    left_score_tuple, right_score_tuple = found_scores[0], found_scores[1]
        elif right_score_tuple and not left_score_tuple and len(found_scores) >= 2:
            for cand in found_scores:
                if cand != right_score_tuple:
                    left_score_tuple = cand
                    break
        elif left_score_tuple and not right_score_tuple and len(found_scores) >= 2:
            for cand in found_scores:
                if cand != left_score_tuple:
                    right_score_tuple = cand
                    break

        # Update LEFT (1st innings defending team) score — keep cached score locked!
        if left_score_tuple:
            sd1 = _to_score_dict(left_score_tuple)
            # Only update cached 1st innings score if it's >= previously locked runs (never overwrite with chasing score)
            prev_sd1 = MATCH_CACHE.get("first_innings_score")
            if not prev_sd1 or sd1["runs"] >= prev_sd1["runs"]:
                MATCH_CACHE["first_innings_score"] = sd1
        cached_sd1 = MATCH_CACHE.get("first_innings_score")
        if cached_sd1:
            data["team1"].update(cached_sd1)
            data["team1"]["displayScore"] = f"{cached_sd1['runs']}-{cached_sd1['wickets']}"
            data["team1"]["displayOv"] = f"({cached_sd1['oversText']})"
        elif data["target"]:
            # Started scraper mid-chase with no 1st innings card cached yet
            data["team1"]["runs"] = 0
            data["team1"]["wickets"] = 0
            data["team1"]["oversText"] = "0.0"
            data["team1"]["balls"] = 0
            data["team1"]["displayScore"] = f"TARGET {data['target']}"
            data["team1"]["displayOv"] = ""

        # Update RIGHT (2nd innings chasing team) LIVE score!
        if right_score_tuple:
            sd2 = _to_score_dict(right_score_tuple)
            MATCH_CACHE["second_innings_score"] = sd2
            data["team2"].update(sd2)
            data["team2"]["displayScore"] = f"{sd2['runs']}-{sd2['wickets']}"
            data["team2"]["displayOv"] = f"({sd2['oversText']})"
            update_run_graph("team2", sd2["runs"], sd2["oversText"])
        elif MATCH_CACHE.get("second_innings_score"):
            sd2 = MATCH_CACHE["second_innings_score"]
            data["team2"].update(sd2)
            data["team2"]["displayScore"] = f"{sd2['runs']}-{sd2['wickets']}"
            data["team2"]["displayOv"] = f"({sd2['oversText']})"
        else:
            data["team2"]["runs"], data["team2"]["wickets"], data["team2"]["oversText"], data["team2"]["balls"] = 0, 0, "0.0", 0
            data["team2"]["displayScore"] = "YET TO BAT"
            data["team2"]["displayOv"] = ""

    # 3. Extract & cache Team Flag / Logo URLs (aligned to locked left=team1, right=team2)
    found_logos = extract_team_logos_from_soup(soup, data["team1"]["abbr"], data["team2"]["abbr"])
    MATCH_CACHE["team_logos"].update(found_logos)
    t1_logo = MATCH_CACHE["team_logos"].get(data["team1"]["abbr"]) or MATCH_CACHE["team_logos"].get("team1", "")
    t2_logo = MATCH_CACHE["team_logos"].get(data["team2"]["abbr"]) or MATCH_CACHE["team_logos"].get("team2", "")
    if t1_logo:
        data["team1"]["logoUrl"] = t1_logo
    if t2_logo:
        data["team2"]["logoUrl"] = t2_logo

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

    # 8. Live Bowler (multi-strategy + scorecard fallback + cache)
    bat_names_set = {data["bat1"]["name"], data["bat2"]["name"]}
    active_ov = data["team2"]["oversText"] if (data["team2"].get("balls", 0) > 0 and data["team2"]["displayScore"] not in ("YET TO BAT", "")) else data["team1"]["oversText"]
    found_bowler = extract_live_bowler(soup, bat_names_set, photos, active_overs_text=active_ov)
    if found_bowler:
        data["bowler"] = found_bowler
        MATCH_CACHE["last_bowler"] = dict(found_bowler)
    elif MATCH_CACHE.get("last_bowler"):
        data["bowler"] = dict(MATCH_CACHE["last_bowler"])

    # 9 & 10. Current Over Number + Balls synced STRICTLY to active innings overs (prevents OVER 58 vs 60.0 mismatch!)
    expected_over_num = 0
    try:
        if active_ov:
            ov_parts = str(active_ov).split(".")
            ov_whole = int(ov_parts[0])
            ov_ball = int(ov_parts[1]) if len(ov_parts) > 1 else 0
            expected_over_num = ov_whole if ov_ball == 0 else (ov_whole + 1)
    except Exception:
        expected_over_num = 0

    best_ov_num = 0
    best_balls = []
    # Try structured per-over blocks first (e.g. .over-row / .overs-slide / .recent-overs > div)
    over_blocks = soup.select(".overs-slide, .over-slide, .over-row, .recent-over, .overs-timeline .over, [class*='over-wrap']")
    parsed_blocks = []
    for blk in over_blocks:
        btxt = blk.get_text(" ", strip=True)
        m_ov = re.search(r"OVER\s*(\d+)", btxt, re.I)
        b_els = blk.select(".over-ball, .ball")
        b_vals = [el.get_text(strip=True).upper() for el in b_els if el.get_text(strip=True) and len(el.get_text(strip=True)) <= 3]
        if m_ov and b_vals:
            parsed_blocks.append((int(m_ov.group(1)), b_vals))

    if parsed_blocks:
        if expected_over_num > 0:
            exact = [p for p in parsed_blocks if p[0] == expected_over_num]
            if exact:
                best_ov_num, best_balls = exact[-1]
            else:
                valid = [p for p in parsed_blocks if p[0] <= expected_over_num]
                if valid:
                    best_ov_num, best_balls = max(valid, key=lambda x: x[0])
        else:
            best_ov_num, best_balls = max(parsed_blocks, key=lambda x: x[0])

    # Fallback: generic ball chips if no labeled over blocks exist
    if not best_balls:
        ball_els = soup.select(".over-ball, .over-balls .ball, .recent-balls .ball")
        if ball_els:
            best_balls = [el.get_text(strip=True).upper() for el in ball_els[-6:] if el.get_text(strip=True) and len(el.get_text(strip=True)) <= 3]

    # Always prefer the exact active innings over number if page regex returned an older over
    if expected_over_num > 0:
        if not best_ov_num or best_ov_num < expected_over_num - 1 or best_ov_num > expected_over_num:
            data["overLabel"] = f"OVER {expected_over_num}:"
        else:
            data["overLabel"] = f"OVER {best_ov_num}:"
    else:
        ov_nums = [int(m.group(1)) for m in re.finditer(r"OVER\s*(\d+)", text_all, re.I)]
        if ov_nums:
            data["overLabel"] = f"OVER {max(ov_nums)}:"

    if best_balls:
        data["overBalls"] = best_balls[-6:]
        last_b = data["overBalls"][-1]
        data["lastBall"] = last_b
        if last_b == "4":
            data["lastEvent"] = "four"
        elif last_b == "6":
            data["lastEvent"] = "six"
        elif "W" in last_b and "WD" not in last_b:
            data["lastEvent"] = "out"
        elif last_b in ("0", "•", "."):
            data["lastEvent"] = "dot"
        elif last_b == "1":
            data["lastEvent"] = "one"
        elif last_b == "2":
            data["lastEvent"] = "two"
        elif last_b == "3":
            data["lastEvent"] = "three"
        elif "WD" in last_b:
            data["lastEvent"] = "wide"
        elif "NB" in last_b:
            data["lastEvent"] = "noball"
        else:
            data["lastEvent"] = "ball"
        total_ov_runs = 0
        for b in data["overBalls"]:
            m = re.match(r"^(\d+)", str(b))
            if m:
                total_ov_runs += int(m.group(1))
            elif "WD" in str(b) or "NB" in str(b):
                total_ov_runs += 1
        data["overRunsText"] = f"= {total_ov_runs} RUNS"
        # Sync exact current-over runs directly into the live graph's active bar
        is_t2_batting = (data["team2"].get("balls", 0) > 0 and data["team2"]["displayScore"] not in ("YET TO BAT", ""))
        if is_t2_batting:
            update_run_graph("team2", data["team2"]["runs"], data["team2"]["oversText"], current_over_runs=total_ov_runs)
        elif data["team1"].get("balls", 0) > 0:
            update_run_graph("team1", data["team1"]["runs"], data["team1"]["oversText"], current_over_runs=total_ov_runs)

    # 11. Live Scorecard rows (merged with persistent /scorecard tab cache)
    bat_table_rows, bowl_table_rows = extract_scorecard_from_soup(soup)
    if bat_table_rows:
        MATCH_CACHE["batting_rows"] = bat_table_rows
    if bowl_table_rows:
        MATCH_CACHE["bowling_rows"] = bowl_table_rows
    data["battingRows"] = list(MATCH_CACHE["batting_rows"])
    data["bowlingRows"] = list(MATCH_CACHE["bowling_rows"])

    # 12. Playing XI extraction & persistent cache merge
    t1_key = data["team1"]["abbr"] or "T1"
    t2_key = data["team2"]["abbr"] or "T2"
    fresh_xi = extract_playing_xi_from_soup(soup, t1_key, t2_key, photos)
    if fresh_xi:
        for k, pls in fresh_xi.items():
            if pls and len(pls) >= len(MATCH_CACHE["xi"].get(k, [])):
                MATCH_CACHE["xi"][k] = pls[:11]
    elif not MATCH_CACHE["xi"] or max((len(v) for v in MATCH_CACHE["xi"].values()), default=0) < 7:
        # Build fallback assigned to actual battingTeam / bowlingTeam until /info Playing XI loads
        bat_key = data.get("battingTeam") or t1_key
        bowl_key = data.get("bowlingTeam") or t2_key
        fallback_seen = set()
        bat_xi, bowl_xi = [], []
        for b in valid_bats:
            u = b["name"]
            if is_valid_player_name(u) and u not in fallback_seen:
                fallback_seen.add(u)
                bat_xi.append({
                    "name": u, "role": "BAT", "photoUrl": b.get("photoUrl", ""),
                    "profileUrl": MATCH_CACHE["player_profile_urls"].get(u, ""),
                })
        for row in (bat_table_rows or MATCH_CACHE.get("batting_rows", [])):
            nm = clean_player_name(row[0])
            if is_valid_player_name(nm) and nm not in fallback_seen:
                fallback_seen.add(nm)
                bat_xi.append({
                    "name": nm, "role": "BAT", "photoUrl": match_photo_for_name(nm, photos),
                    "profileUrl": MATCH_CACHE["player_profile_urls"].get(nm, ""),
                })
        if data["bowler"]["name"] and data["bowler"]["name"] != "BOWLER":
            u = data["bowler"]["name"]
            if is_valid_player_name(u) and u not in fallback_seen:
                fallback_seen.add(u)
                bowl_xi.append({
                    "name": u, "role": "BOWL", "photoUrl": data["bowler"].get("photoUrl", ""),
                    "profileUrl": MATCH_CACHE["player_profile_urls"].get(u, ""),
                })
        for row in (bowl_table_rows or MATCH_CACHE.get("bowling_rows", [])):
            nm = clean_player_name(row[0])
            if is_valid_player_name(nm) and nm not in fallback_seen:
                fallback_seen.add(nm)
                bowl_xi.append({
                    "name": nm, "role": "BOWL", "photoUrl": match_photo_for_name(nm, photos),
                    "profileUrl": MATCH_CACHE["player_profile_urls"].get(nm, ""),
                })
        if bat_xi or bowl_xi:
            MATCH_CACHE["xi"] = {bat_key: bat_xi[:11], bowl_key: bowl_xi[:11]}

    # Backfill latest harvested photos into cached Playing XI + bottom 3 cards every poll
    for k, pls in MATCH_CACHE["xi"].items():
        for pl in pls:
            if not pl.get("photoUrl"):
                pl["photoUrl"] = match_photo_for_name(pl["name"], photos)
            if not pl.get("profileUrl"):
                pl["profileUrl"] = MATCH_CACHE["player_profile_urls"].get(pl["name"], "")
    for slot in ("bat1", "bat2", "bowler"):
        if not data[slot].get("photoUrl"):
            data[slot]["photoUrl"] = match_photo_for_name(data[slot].get("name", ""), photos)

    MATCH_CACHE["player_photos"] = photos
    data["playerPhotos"] = dict(photos)
    data["xi"] = {k: list(v) for k, v in MATCH_CACHE["xi"].items()}

    extract_match_info_panels(soup, data["team1"].get("abbr", ""), data["team2"].get("abbr", ""))
    data["venueName"] = MATCH_CACHE.get("venue_name", "")
    if MATCH_CACHE.get("pitch_report"):
        data["pitchReport"] = {**data["pitchReport"], **MATCH_CACHE["pitch_report"]}
    if MATCH_CACHE.get("head_to_head"):
        data["headToHead"] = dict(MATCH_CACHE["head_to_head"])
    if MATCH_CACHE.get("team_form"):
        data["teamForm"] = {
            "team1": list(MATCH_CACHE["team_form"].get("team1", [])),
            "team2": list(MATCH_CACHE["team_form"].get("team2", [])),
        }
    if MATCH_CACHE.get("team_comparison"):
        data["teamComparison"] = dict(MATCH_CACHE["team_comparison"])
    if MATCH_CACHE.get("points_table"):
        data["pointsTable"] = list(MATCH_CACHE["points_table"])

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
            try:
                for _y in (400, 900, 1500, 0):
                    xi_page.evaluate(f"window.scrollTo(0, {_y})")
                    time.sleep(0.4)
            except Exception:
                pass
            # Click Playing XI / Squads button/tab if present, then click both team tabs
            for label in ("Playing XI", "Squads", "Info"):
                try:
                    btn = xi_page.get_by_text(label, exact=False).first
                    if btn.is_visible(timeout=1500):
                        btn.click(timeout=2000)
                        time.sleep(1.8)
                except Exception:
                    pass
            # Harvest team 1 and team 2 separately if CREX uses a team switcher inside Playing XI
            for tk in (t1_key, t2_key):
                if not tk or tk in ("T1", "T2"):
                    continue
                try:
                    tbtn = xi_page.get_by_text(tk, exact=True).first
                    if tbtn.is_visible(timeout=1000):
                        tbtn.click(timeout=1500)
                        time.sleep(1.5)
                        t_soup = BeautifulSoup(xi_page.content(), "html.parser")
                        t_photos = harvest_player_photos(t_soup, MATCH_CACHE["player_photos"])
                        MATCH_CACHE["player_photos"] = t_photos
                        t_xi = extract_playing_xi_from_soup(t_soup, t1_key, t2_key, t_photos)
                        if t_xi:
                            for k, pls in t_xi.items():
                                if len(pls) >= len(MATCH_CACHE["xi"].get(k, [])):
                                    MATCH_CACHE["xi"][k] = pls[:11]
                except Exception:
                    pass
            for label in ("Pitch", "Head to Head", "Points Table", "Comparison"):
                try:
                    btn = xi_page.get_by_text(label, exact=False).first
                    if btn.is_visible(timeout=1000):
                        btn.click(timeout=1500)
                        time.sleep(1.0)
                except Exception:
                    pass
            html = xi_page.content()
            soup = BeautifulSoup(html, "html.parser")
            photos = harvest_player_photos(soup, MATCH_CACHE["player_photos"])
            MATCH_CACHE["player_photos"] = photos
            logos = extract_team_logos_from_soup(soup, t1_key, t2_key)
            MATCH_CACHE["team_logos"].update(logos)
            extract_match_info_panels(soup, t1_key, t2_key)

            # Sync scorecard tables whenever present (especially on /scorecard)
            s_bat, s_bowl = extract_scorecard_from_soup(soup)
            if s_bat:
                MATCH_CACHE["batting_rows"] = s_bat
            if s_bowl:
                MATCH_CACHE["bowling_rows"] = s_bowl
            if s_bat or s_bowl:
                MATCH_CACHE["last_sc_fetch"] = time.time()
                print(f"[INFO] Synced Scorecard from {candidate_url}: {len(s_bat)} batters, {len(s_bowl)} bowlers")

            found_xi = extract_playing_xi_from_soup(soup, t1_key, t2_key, photos)
            if found_xi:
                for k, pls in found_xi.items():
                    if len(pls) >= len(MATCH_CACHE["xi"].get(k, [])):
                        MATCH_CACHE["xi"][k] = pls[:11]
                print(f"[INFO] Synced Playing XI from {candidate_url}: "
                      f"{ {k: len(v) for k, v in MATCH_CACHE['xi'].items()} } "
                      f"({len(photos)} photos)")
        except Exception as exc:
            print(f"[WARN] XI tab sync failed on {candidate_url}: {exc}")

    MATCH_CACHE["last_xi_fetch"] = time.time()



# ==================== CRICBUZZ AUTO SCRAPER SUPPORT ====================
def is_cricbuzz_url(url):
    return "cricbuzz.com" in (url or "").lower()


def build_cricbuzz_urls(base_url):
    """Build live, scorecard, and squads/Playing XI URLs from any Cricbuzz match link."""
    if not is_cricbuzz_url(base_url):
        return {}
    parts = urlsplit(base_url)
    m = re.search(r"/(?:live-cricket-scores|live-cricket-scorecard|cricket-match-squads|cricket-scores|cricket-match-facts)/(\d+)(?:/([^/?#]+))?", parts.path, re.I)
    if not m:
        return {"live": base_url, "scorecard": "", "squads": ""}
    match_id = m.group(1)
    slug = m.group(2) or "match"
    base = f"{parts.scheme}://{parts.netloc}"
    return {
        "live": f"{base}/live-cricket-scores/{match_id}/{slug}",
        "scorecard": f"{base}/live-cricket-scorecard/{match_id}/{slug}",
        "squads": f"{base}/cricket-match-squads/{match_id}/{slug}",
    }


def extract_cricbuzz_xi_from_soup(soup, t1_abbr, t2_abbr, photos):
    """Extract Playing XI from Cricbuzz /cricket-match-squads/ page."""
    t1_key = t1_abbr or "T1"
    t2_key = t2_abbr or "T2"
    team_xi = {}

    def _parse_cards(container):
        players = []
        seen = set()
        for a_el in container.select('a[href*="/profiles/"]'):
            raw_txt = re.sub(r"\s+", " ", a_el.get_text(" ", strip=True))
            if not raw_txt:
                continue
            parent = a_el.parent
            card_txt = parent.get_text(" ", strip=True) if parent else raw_txt
            if any(skip in card_txt.lower() for skip in ("bench", "substitute", "support staff")):
                continue
            is_cap = bool(re.search(r"\(\s*c\s*(?:&\s*wk)?\s*\)|\bcaptain\b", f"{raw_txt} {card_txt}", re.I))
            is_wk = bool(re.search(r"\(\s*(?:c\s*&\s*)?wk\s*\)|\bwk\b|\bkeeper\b", f"{raw_txt} {card_txt}", re.I))
            nm = clean_player_name(raw_txt)
            if not is_valid_player_name(nm) or nm in seen:
                continue
            seen.add(nm)
            role = infer_role(card_txt)
            if is_wk and role == "BAT":
                role = "WK"
            purl = extract_img_from_container(parent, allow_team=False) if parent else ""
            if not purl:
                purl = match_photo_for_name(nm, photos)
            if purl:
                photos[nm] = purl
            href = a_el.get("href") or ""
            prof_url = href if href.startswith("http") else ("https://www.cricbuzz.com" + href if href.startswith("/") else "")
            if prof_url:
                MATCH_CACHE["player_profile_urls"][nm] = prof_url
            players.append({
                "name": nm, "role": role, "photoUrl": purl, "profileUrl": prof_url,
                "isCaptain": is_cap, "isWk": is_wk,
            })
            if len(players) >= 11:
                break
        players.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
        return players

    # Cricbuzz splits squads into left (team1) and right (team2) columns
    left_col = soup.select_one(".cb-play11-lft-col, .cb-squad-lft-col")
    right_col = soup.select_one(".cb-play11-rt-col, .cb-squad-rt-col")
    if left_col and right_col:
        p1 = _parse_cards(left_col)
        p2 = _parse_cards(right_col)
        if p1:
            team_xi[t1_key] = p1
        if p2:
            team_xi[t2_key] = p2
        return team_xi

    # Fallback: harvest all /profiles/ links and split into 11 + 11
    all_p = []
    seen_all = set()
    for a_el in soup.select('a[href*="/profiles/"]'):
        raw_txt = re.sub(r"\s+", " ", a_el.get_text(" ", strip=True))
        nm = clean_player_name(raw_txt)
        if not is_valid_player_name(nm) or nm in seen_all:
            continue
        seen_all.add(nm)
        parent = a_el.parent
        card_txt = parent.get_text(" ", strip=True) if parent else raw_txt
        is_cap = bool(re.search(r"\(\s*c\s*(?:&\s*wk)?\s*\)|\bcaptain\b", f"{raw_txt} {card_txt}", re.I))
        is_wk = bool(re.search(r"\(\s*(?:c\s*&\s*)?wk\s*\)|\bwk\b|\bkeeper\b", f"{raw_txt} {card_txt}", re.I))
        role = infer_role(card_txt)
        if is_wk and role == "BAT":
            role = "WK"
        purl = (extract_img_from_container(parent, allow_team=False) if parent else "") or match_photo_for_name(nm, photos)
        if purl:
            photos[nm] = purl
        href = a_el.get("href") or ""
        prof_url = href if href.startswith("http") else ("https://www.cricbuzz.com" + href if href.startswith("/") else "")
        if prof_url:
            MATCH_CACHE["player_profile_urls"][nm] = prof_url
        all_p.append({
            "name": nm, "role": role, "photoUrl": purl, "profileUrl": prof_url,
            "isCaptain": is_cap, "isWk": is_wk,
        })
        if len(all_p) >= 22:
            break
    if len(all_p) >= 11:
        p1 = all_p[:11]
        p1.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
        team_xi[t1_key] = p1
        if len(all_p) > 11:
            p2 = all_p[11:22]
            p2.sort(key=lambda pl: (0 if pl.get("isCaptain") else 1))
            team_xi[t2_key] = p2
    return team_xi


def extract_cricbuzz_scorecard_from_soup(soup):
    """Extract batting & bowling rows from Cricbuzz /live-cricket-scorecard/ page."""
    bat_rows, bowl_rows = [], []
    seen_bat, seen_bowl = set(), set()
    for row in soup.select(".cb-scrd-itms"):
        cols = [re.sub(r"\s+", " ", c.get_text(" ", strip=True)) for c in row.select("div.cb-col")]
        if len(cols) < 5:
            continue
        raw_nm = clean_player_name(cols[0])
        if not is_valid_player_name(raw_nm):
            continue
        # Bowling rows have: Bowler | O | M | R | W | NB | WD | ECO
        if len(cols) >= 8 and re.fullmatch(r"\d+(?:\.\d+)?", cols[1]) and re.fullmatch(r"\d+", cols[2]):
            if raw_nm not in seen_bowl:
                seen_bowl.add(raw_nm)
                bowl_rows.append([raw_nm, cols[1], cols[2], cols[3], cols[4], cols[7]])
        # Batting rows have: Batter | Dismissal | R | B | 4s | 6s | SR
        elif len(cols) >= 4 and re.fullmatch(r"\d+", cols[2]) and re.fullmatch(r"\d+", cols[3]):
            if raw_nm not in seen_bat:
                seen_bat.add(raw_nm)
                d_txt = cols[1] or ""
                is_no = "not out" in d_txt.lower() or "batting" in d_txt.lower()
                bat_rows.append([raw_nm, "NOT OUT" if is_no else d_txt[:22], "", f"{cols[2]} ({cols[3]})", is_no])
    return bat_rows[:11], bowl_rows[:10]


def parse_cricbuzz_html(html, url=""):
    """Parse Cricbuzz live cricket score page into the shared LATEST_DATA structure."""
    soup = BeautifulSoup(html, "html.parser")
    data = {
        k: (dict(v) if isinstance(v, dict) else list(v) if isinstance(v, list) else v)
        for k, v in LATEST_DATA.items()
    }
    text_all = re.sub(r"\s+", " ", soup.get_text(" ", strip=True))

    if url and MATCH_CACHE["match_sig"] != url:
        reset_match_state(url)

    m_fmt = detect_match_format(url or CONFIG["crex_url"], soup, text_all)
    if m_fmt:
        MATCH_CACHE["match_format"] = m_fmt
    data["matchFormat"] = MATCH_CACHE.get("match_format") or "T20"

    # Team names from title / og:title / h1
    title_cands = []
    if soup.title and soup.title.string:
        title_cands.append(soup.title.string)
    og = soup.select_one('meta[property="og:title"]')
    if og and og.get("content"):
        title_cands.append(og.get("content"))
    for h in soup.select("h1"):
        title_cands.append(h.get_text(" ", strip=True))

    t1_name, t2_name = "", ""
    for cand in title_cands:
        m = re.search(
            r"([A-Za-z][A-Za-z0-9\s\-&]{1,24}?)\s+vs?\s+([A-Za-z][A-Za-z0-9\s\-&]{1,24}?)"
            r"(?:\s*[,|\-•]|\s+\d|\s+LIVE|\s+Match|\s+Score|$)",
            cand, re.I
        )
        if m:
            c1, c2 = clean_team_name(m.group(1)), clean_team_name(m.group(2))
            if c1 and c2 and c1 != c2:
                t1_name, t2_name = c1, c2
                break

    t1_abbr = make_abbr(t1_name) if t1_name else (data["team1"].get("abbr") or "")
    t2_abbr = make_abbr(t2_name) if t2_name else (data["team2"].get("abbr") or "")

    # Status text
    status_el = soup.select_one(".cb-text-inprogress, .cb-text-complete, .cb-text-stumps, .cb-text-live, .cb-text-need, .cb-text-lunch, .cb-text-tea")
    status_txt = re.sub(r"\s+", " ", status_el.get_text(" ", strip=True)).strip() if status_el else ""
    if status_txt:
        data["stripStatus"] = status_txt[:64].upper()
        data["centerStatus"] = status_txt[:22].upper()
    elif t1_abbr and t2_abbr:
        data["stripStatus"] = f"{t1_abbr} VS {t2_abbr} LIVE"
        data["centerStatus"] = "LIVE MATCH"

    # Extract team scores (e.g. "IND 259/6 (20)" or "SL 242/10 (19.4)")
    found_scores = []
    seen_sig = set()
    for blk in soup.select(".cb-min-bat-rw, .cb-min-tm, .cb-hmscg-bat-txt, .cb-hmscg-bwl-txt"):
        bt = re.sub(r"\s+", " ", blk.get_text(" ", strip=True))
        for m in re.finditer(r"\b([A-Z]{2,5})\s+(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(?([\d.]+)?\)?", bt):
            ab, r, w, ov = m.group(1), int(m.group(2)), int(m.group(3)), (m.group(4) or "0.0")
            sig = f"{ab}-{r}-{w}-{ov}"
            if sig not in seen_sig:
                seen_sig.add(sig)
                found_scores.append((ab, r, w, ov))

    if not found_scores:
        for m in re.finditer(r"\b([A-Z]{2,5})\s+(\d{1,3})\s*[-/]\s*(\d{1,2})\s*\(([\d.]+)\)", text_all[:2000]):
            ab, r, w, ov = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
            sig = f"{ab}-{r}-{w}-{ov}"
            if sig not in seen_sig:
                seen_sig.add(sig)
                found_scores.append((ab, r, w, ov))

    scores_by_abbr = {}
    for ab, r, w, ov in found_scores:
        if ab not in scores_by_abbr:
            scores_by_abbr[ab] = (r, w, ov)
    if (not t1_abbr or not t2_abbr) and len(scores_by_abbr) >= 2:
        keys = list(scores_by_abbr.keys())
        t1_abbr, t2_abbr = keys[0], keys[1]

    chasing_abbr = detect_chasing_team(text_all, status_txt, t1_abbr, t2_abbr, t1_name, t2_name)
    is_second_innings = bool(chasing_abbr or len(scores_by_abbr) >= 2 or MATCH_CACHE.get("innings") == 2)

    if chasing_abbr and t1_abbr and t2_abbr:
        defending_abbr = t1_abbr if t1_abbr != chasing_abbr else t2_abbr
        if MATCH_CACHE.get("first_innings_team") != defending_abbr:
            MATCH_CACHE["first_innings_team"] = defending_abbr
            MATCH_CACHE["second_innings_team"] = chasing_abbr
            MATCH_CACHE["first_innings_name"] = t1_name if t1_abbr == defending_abbr else t2_name
            MATCH_CACHE["second_innings_name"] = t1_name if t1_abbr == chasing_abbr else t2_name
            MATCH_CACHE["first_innings_score"] = None
            MATCH_CACHE["second_innings_score"] = None
    elif not MATCH_CACHE.get("first_innings_team") and t1_abbr and t2_abbr:
        MATCH_CACHE["first_innings_team"] = t1_abbr
        MATCH_CACHE["first_innings_name"] = t1_name
        MATCH_CACHE["second_innings_team"] = t2_abbr
        MATCH_CACHE["second_innings_name"] = t2_name

    left_abbr = MATCH_CACHE.get("first_innings_team") or t1_abbr
    left_name = MATCH_CACHE.get("first_innings_name") or t1_name
    right_abbr = MATCH_CACHE.get("second_innings_team") or t2_abbr
    right_name = MATCH_CACHE.get("second_innings_name") or t2_name

    data["team1"].update({"abbr": left_abbr, "name": left_name, "short": (left_name or left_abbr)[:10]})
    data["team2"].update({"abbr": right_abbr, "name": right_name, "short": (right_name or right_abbr)[:10]})

    if not is_second_innings:
        MATCH_CACHE["innings"] = 1
        data["innings"] = 1
        data["battingTeam"] = left_abbr
        data["bowlingTeam"] = right_abbr
        if left_abbr in scores_by_abbr:
            r, w, ov = scores_by_abbr[left_abbr]
            sd = {"runs": r, "wickets": w, "oversText": ov, "balls": overs_to_balls(ov)}
            MATCH_CACHE["first_innings_score"] = sd
            data["team1"].update(sd)
            data["team1"]["displayScore"] = f"{r}-{w}"
            data["team1"]["displayOv"] = f"({ov})"
            update_run_graph("team1", r, ov)
        data["team2"].update({"runs": 0, "wickets": 0, "oversText": "0.0", "balls": 0, "displayScore": "YET TO BAT", "displayOv": ""})
    else:
        MATCH_CACHE["innings"] = 2
        data["innings"] = 2
        data["battingTeam"] = right_abbr
        data["bowlingTeam"] = left_abbr
        if left_abbr in scores_by_abbr:
            r, w, ov = scores_by_abbr[left_abbr]
            sd1 = {"runs": r, "wickets": w, "oversText": ov, "balls": overs_to_balls(ov)}
            MATCH_CACHE["first_innings_score"] = sd1
        if MATCH_CACHE.get("first_innings_score"):
            sd1 = MATCH_CACHE["first_innings_score"]
            data["team1"].update(sd1)
            data["team1"]["displayScore"] = f"{sd1['runs']}-{sd1['wickets']}"
            data["team1"]["displayOv"] = f"({sd1['oversText']})"
        if right_abbr in scores_by_abbr:
            r, w, ov = scores_by_abbr[right_abbr]
            sd2 = {"runs": r, "wickets": w, "oversText": ov, "balls": overs_to_balls(ov)}
            MATCH_CACHE["second_innings_score"] = sd2
            data["team2"].update(sd2)
            data["team2"]["displayScore"] = f"{r}-{w}"
            data["team2"]["displayOv"] = f"({ov})"
            update_run_graph("team2", r, ov)
        elif MATCH_CACHE.get("second_innings_score"):
            sd2 = MATCH_CACHE["second_innings_score"]
            data["team2"].update(sd2)
            data["team2"]["displayScore"] = f"{sd2['runs']}-{sd2['wickets']}"
            data["team2"]["displayOv"] = f"({sd2['oversText']})"

    # CRR / RRR / Partnership
    crr_m = re.search(r"CRR[:\s]+([\d.]+)", text_all, re.I)
    if crr_m:
        data["crr"] = crr_m.group(1)
    rrr_m = re.search(r"(?:REQ|RRR)[:\s]+([\d.]+)", text_all, re.I)
    if rrr_m:
        data["rrr"] = rrr_m.group(1)
    ps_m = re.search(r"Partnership[:\s]+(\d+\s*\(\d+\))", text_all, re.I)
    if ps_m:
        data["pship"] = ps_m.group(1).replace(" ", "")
    lw_m = re.search(r"Last\s*Wkt[:\s]+([^|•]{4,50})", text_all, re.I)
    if lw_m:
        data["lastWkt"] = lw_m.group(1).strip().upper()

    # Live batters & bowler from Cricbuzz .cb-min-inf rows
    photos = dict(MATCH_CACHE["player_photos"])
    bats, bowls = [], []
    for row in soup.select(".cb-min-inf .cb-col-100"):
        a_el = row.select_one('a[href*="/profiles/"]')
        if not a_el:
            continue
        raw_nm = a_el.get_text(" ", strip=True)
        nm = clean_player_name(raw_nm)
        if not is_valid_player_name(nm):
            continue
        href = a_el.get("href") or ""
        prof_url = href if href.startswith("http") else ("https://www.cricbuzz.com" + href if href.startswith("/") else "")
        if prof_url:
            MATCH_CACHE["player_profile_urls"][nm] = prof_url
        nums = [re.sub(r"\s+", "", c.get_text(strip=True)) for c in row.select("div.cb-col") if c.get_text(strip=True)][1:]
        if len(nums) >= 4 and re.fullmatch(r"\d+", nums[0]) and re.fullmatch(r"\d+", nums[1]):
            r, b = int(nums[0]), int(nums[1])
            fours = int(nums[2]) if len(nums) > 2 and nums[2].isdigit() else 0
            sixes = int(nums[3]) if len(nums) > 3 and nums[3].isdigit() else 0
            sr = nums[4] if len(nums) > 4 else (f"{(r / b * 100):.2f}" if b > 0 else "0.00")
            bats.append({
                "name": nm, "runs": r, "balls": b, "fours": fours, "sixes": sixes,
                "sr": sr, "striker": "*" in raw_nm, "photoUrl": match_photo_for_name(nm, photos),
            })
        elif len(nums) >= 4 and re.fullmatch(r"\d+(?:\.\d+)?", nums[0]) and re.fullmatch(r"\d+", nums[2]):
            ov = nums[0]
            r = int(nums[2])
            w = int(nums[3]) if nums[3].isdigit() else 0
            eco = nums[4] if len(nums) > 4 else f"{(r / max(overs_to_balls(ov)/6, 0.1)):.2f}"
            bowls.append({
                "name": nm, "wickets": w, "runs": r, "balls": overs_to_balls(ov),
                "oversText": ov, "eco": eco, "photoUrl": match_photo_for_name(nm, photos),
            })

    if len(bats) >= 1:
        data["bat1"] = bats[0]
    if len(bats) >= 2:
        data["bat2"] = bats[1]
    if bowls:
        data["bowler"] = bowls[0]
        MATCH_CACHE["last_bowler"] = dict(bowls[0])
    elif MATCH_CACHE.get("last_bowler"):
        data["bowler"] = dict(MATCH_CACHE["last_bowler"])

    # Recent balls (e.g. "Recent: ... 1 4 0 W 6 2")
    rec_m = re.search(r"Recent[:\s]+(?:\.{2,3}\s*)?([0-9WwNbDdLb\s|]{3,40})", text_all, re.I)
    if rec_m:
        toks = [t.upper() for t in re.split(r"[\s|]+", rec_m.group(1).strip()) if t and len(t) <= 3 and re.fullmatch(r"[0-6WNBDL]+", t, re.I)]
        if toks:
            data["overBalls"] = toks[-6:]
            last_b = data["overBalls"][-1]
            data["lastBall"] = last_b
            data["lastEvent"] = "four" if last_b == "4" else "six" if last_b == "6" else "out" if ("W" in last_b and "WD" not in last_b) else "dot" if last_b == "0" else "wide" if "WD" in last_b else "noball" if "NB" in last_b else "ball"
            ov_r = sum(int(m.group(1)) for b in data["overBalls"] for m in [re.match(r"^(\d+)", b)] if m)
            data["overRunsText"] = f"= {ov_r} RUNS"

    data["battingRows"] = list(MATCH_CACHE["batting_rows"])
    data["bowlingRows"] = list(MATCH_CACHE["bowling_rows"])
    data["xi"] = {k: list(v) for k, v in MATCH_CACHE["xi"].items()}
    data["playerPhotos"] = dict(photos)
    data["runGraph"] = {"team1": list(RUN_GRAPH_HISTORY["team1_overs"]), "team2": list(RUN_GRAPH_HISTORY["team2_overs"])}
    data["source_url"] = CONFIG["crex_url"]
    data["source_type"] = "cricbuzz"
    data["updated_at"] = time.strftime("%H:%M:%S")
    return data


def sync_cricbuzz_tabs(base_url):
    """Fetch Cricbuzz scorecard & Playing XI via lightweight urllib (fast + low RAM)."""
    urls = build_cricbuzz_urls(base_url)
    t1_key = LATEST_DATA["team1"].get("abbr") or "T1"
    t2_key = LATEST_DATA["team2"].get("abbr") or "T2"
    hdrs = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/120 Safari/537.36"}

    if urls.get("scorecard"):
        try:
            req = urllib.request.Request(urls["scorecard"], headers=hdrs)
            with urllib.request.urlopen(req, timeout=12) as resp:
                sc_soup = BeautifulSoup(resp.read().decode("utf-8", errors="ignore"), "html.parser")
            s_bat, s_bowl = extract_cricbuzz_scorecard_from_soup(sc_soup)
            if s_bat:
                MATCH_CACHE["batting_rows"] = s_bat
            if s_bowl:
                MATCH_CACHE["bowling_rows"] = s_bowl
            MATCH_CACHE["last_sc_fetch"] = time.time()
        except Exception as exc:
            print(f"[WARN] Cricbuzz scorecard sync failed: {exc}")

    if urls.get("squads"):
        try:
            req = urllib.request.Request(urls["squads"], headers=hdrs)
            with urllib.request.urlopen(req, timeout=12) as resp:
                sq_soup = BeautifulSoup(resp.read().decode("utf-8", errors="ignore"), "html.parser")
            photos = dict(MATCH_CACHE["player_photos"])
            found_xi = extract_cricbuzz_xi_from_soup(sq_soup, t1_key, t2_key, photos)
            MATCH_CACHE["player_photos"] = photos
            if found_xi:
                for k, pls in found_xi.items():
                    if len(pls) >= len(MATCH_CACHE["xi"].get(k, [])):
                        MATCH_CACHE["xi"][k] = pls[:11]
                print(f"[INFO] Synced Cricbuzz Playing XI: { {k: len(v) for k, v in MATCH_CACHE['xi'].items()} }")
        except Exception as exc:
            print(f"[WARN] Cricbuzz squads sync failed: {exc}")

    MATCH_CACHE["last_xi_fetch"] = time.time()
# ==================== END CRICBUZZ SUPPORT ====================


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
                if is_cricbuzz_url(url):
                    cb_urls = build_cricbuzz_urls(url)
                    live_url = cb_urls.get("live") or url
                    if loaded_url != url:
                        print(f"[INFO] Loading Cricbuzz: {live_url}")
                        reset_match_state(url)
                        loaded_url = url
                    # Lightweight urllib poll for Cricbuzz (super fast & low RAM)
                    try:
                        req = urllib.request.Request(
                            live_url,
                            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/120 Safari/537.36"},
                        )
                        with urllib.request.urlopen(req, timeout=10) as resp:
                            cb_html = resp.read().decode("utf-8", errors="ignore")
                        LATEST_DATA.update(parse_cricbuzz_html(cb_html, url))
                    except Exception:
                        live_page.goto(live_url, wait_until="domcontentloaded", timeout=25000)
                        LATEST_DATA.update(parse_cricbuzz_html(live_page.content(), url))

                    xi_counts = [len(v) for v in MATCH_CACHE["xi"].values()]
                    xi_missing = len(xi_counts) < 2 or any(c < 11 for c in xi_counts)
                    elapsed_xi = time.time() - MATCH_CACHE["last_xi_fetch"]
                    elapsed_sc = time.time() - MATCH_CACHE["last_sc_fetch"]
                    if (xi_missing and elapsed_xi > CONFIG["xi_refresh_seconds"]) or elapsed_sc > CONFIG["scorecard_refresh_seconds"]:
                        sync_cricbuzz_tabs(url)
                else:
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
                    elapsed_xi = time.time() - MATCH_CACHE["last_xi_fetch"]
                    elapsed_sc = time.time() - MATCH_CACHE["last_sc_fetch"]
                    info_missing = (not MATCH_CACHE.get("pitch_report")) or (not MATCH_CACHE.get("points_table"))
                    if ((xi_missing or info_missing) and elapsed_xi > CONFIG["xi_refresh_seconds"]) or elapsed_sc > CONFIG["scorecard_refresh_seconds"]:
                        sync_xi_from_info_tab(xi_page, url)
            except Exception as exc:
                print(f"[ERR] Scrape failed: {exc}")
            time.sleep(CONFIG["poll_seconds"])


@app.route("/")
def serve_overlay():
    for candidate in (
        "index.html",
        "16_9 Animated Cricket Live Scoreboard (13) (1).html",
        "16_9 Animated Cricket Live Scoreboard (3).html",
    ):
        if os.path.exists(candidate):
            return send_from_directory(".", candidate)
    html_files = sorted(f for f in os.listdir(".") if f.lower().endswith(".html"))
    if html_files:
        return send_from_directory(".", html_files[0])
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
    LATEST_DATA.update({
        "venueName": "",
        "pitchReport": {
            "matches": "", "winBatFirstPct": "", "winBowlFirstPct": "",
            "avg1st": "", "avg2nd": "", "highestTotal": "", "lowestTotal": "", "highestChased": "",
            "paceWkts": "", "spinWkts": "", "pacePct": "", "spinPct": "",
        },
        "headToHead": {"t1Wins": 0, "t2Wins": 0, "matches": []},
        "teamForm": {"team1": [], "team2": []},
        "teamComparison": {
            "overall": {"played": ["--", "--"], "winPct": ["--", "--"], "avg": ["--", "--"], "high": ["--", "--"], "low": ["--", "--"]},
            "onVenue": {"played": ["--", "--"], "winPct": ["--", "--"], "avg": ["--", "--"], "high": ["--", "--"], "low": ["--", "--"]},
        },
        "pointsTable": [],
        "battingRows": [],
        "bowlingRows": [],
        "xi": {},
        "playerPhotos": {},
        "runGraph": {"team1": [], "team2": []},
        "source_url": url,
    })
    return jsonify({"ok": True, "url": url, "source_type": "cricbuzz" if is_cricbuzz_url(url) else "crex"})



STAT_HEADER_MAP = {
    "M": "Matches", "MAT": "Matches", "MATCHES": "Matches",
    "I": "Innings", "INN": "Innings", "INNS": "Innings", "INNINGS": "Innings",
    "R": "Runs", "RUNS": "Runs",
    "HS": "Highest", "HIGH": "Highest", "HIGHEST": "Highest",
    "AVG": "Average", "AVE": "Average", "AVERAGE": "Average",
    "SR": "Strike Rate", "STRIKE RATE": "Strike Rate",
    "100": "100s", "100S": "100s", "50": "50s", "50S": "50s",
    "4S": "4s", "6S": "6s",
    "W": "Wickets", "WKT": "Wickets", "WKTS": "Wickets", "WICKETS": "Wickets",
    "ECON": "Economy", "ECO": "Economy", "ER": "Economy", "ECONOMY": "Economy",
    "BBM": "Best", "BBI": "Best", "BEST": "Best",
    "5W": "5W", "5WI": "5W", "4W": "4W", "3W": "3W",
    "NO": "Not Outs", "BF": "Balls Faced", "OV": "Overs",
}


def _pretty_stat_label(raw_lbl, fallback_idx):
    key = re.sub(r"[^A-Z0-9\s]", "", (raw_lbl or "").upper()).strip()
    if key in STAT_HEADER_MAP:
        return STAT_HEADER_MAP[key]
    return raw_lbl.strip()[:14] if raw_lbl and raw_lbl.strip() else f"Stat {fallback_idx}"


@app.route("/api/player_stats")
def get_player_stats():
    name = clean_player_name(request.args.get("name", ""))
    if not name:
        return jsonify({"ok": False, "error": "Missing player name"}), 400

    prof_url = request.args.get("url", "").strip() or MATCH_CACHE["player_profile_urls"].get(name, "")
    # Fuzzy match abbreviated name (e.g. "A PATEL" -> "AXAR PATEL") against cached profile URLs
    if not prof_url and MATCH_CACHE["player_profile_urls"]:
        k_toks = [t.strip(".") for t in name.split() if t.strip(".")]
        if k_toks:
            k_first, k_last = k_toks[0], k_toks[-1]
            for pk, pu in MATCH_CACHE["player_profile_urls"].items():
                p_toks = [t.strip(".") for t in clean_player_name(pk).split() if t.strip(".")]
                if p_toks and len(k_last) >= 3 and k_last == p_toks[-1] and k_first[0] == p_toks[0][0]:
                    prof_url = pu
                    name = clean_player_name(pk)
                    break

    cached = MATCH_CACHE["player_stats_cache"].get(name)
    if cached:
        return jsonify({"ok": True, "name": name, "stats": cached, "photoUrl": MATCH_CACHE["player_photos"].get(name, "")})

    if not prof_url or not prof_url.startswith("http"):
        return jsonify({"ok": False, "name": name, "error": "Profile URL unavailable (sync Playing XI first)"})

    stats_out = {}
    found_photo = ""

    def _parse_stats_soup(s_obj):
        out = {}
        photo = ""
        for img in s_obj.select(".player-img img, .profile-img img, img[class*='player'], img[src*='cricketvectors']"):
            u = extract_img_from_tag(img, allow_team=False)
            if u:
                photo = u
                break
        for table in s_obj.select("table"):
            rows = table.select("tr")
            if len(rows) < 2:
                continue
            headers = [re.sub(r"\s+", " ", c.get_text(" ", strip=True)) for c in rows[0].select("th, td")]
            if len(headers) < 3:
                continue
            for tr in rows[1:]:
                cols = [re.sub(r"\s+", " ", c.get_text(" ", strip=True)) for c in tr.select("th, td")]
                if len(cols) < 3:
                    continue
                head = cols[0].upper()
                fmt_key = "TEST" if "TEST" in head else ("ODI" if "ODI" in head else ("T20" if "T20" in head else ""))
                if not fmt_key:
                    continue
                pairs = []
                for idx in range(1, min(len(cols), 9)):
                    lbl = _pretty_stat_label(headers[idx] if idx < len(headers) else "", idx)
                    pairs.append([lbl, cols[idx] or "--"])
                if fmt_key not in out and pairs:
                    out[fmt_key] = pairs
        return out, photo

    # Fast, low-RAM HTTP fetch first (avoids spawning a 2nd Chromium on Render 512MB)
    try:
        req = urllib.request.Request(
            prof_url,
            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/120 Safari/537.36"},
        )
        with urllib.request.urlopen(req, timeout=12) as resp:
            raw_html = resp.read().decode("utf-8", errors="ignore")
        stats_out, found_photo = _parse_stats_soup(BeautifulSoup(raw_html, "html.parser"))
        if found_photo:
            MATCH_CACHE["player_photos"][name] = found_photo
    except Exception:
        pass

    # Fallback to Playwright only if urllib didn't find the stats table
    if not stats_out and PLAYWRIGHT_OK:
      try:
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            page = browser.new_page(viewport={"width": 1280, "height": 900})
            page.goto(prof_url, wait_until="domcontentloaded", timeout=25000)
            time.sleep(2.2)
            # Expand Batting / Bowling tabs if present
            for tab_lbl in ("Career Stats", "Stats", "Batting", "Bowling"):
                try:
                    btn = page.get_by_text(tab_lbl, exact=False).first
                    if btn.is_visible(timeout=800):
                        btn.click(timeout=1200)
                        time.sleep(0.8)
                except Exception:
                    pass
            soup = BeautifulSoup(page.content(), "html.parser")
            browser.close()

        stats_out, found_photo = _parse_stats_soup(soup)
        if found_photo:
            MATCH_CACHE["player_photos"][name] = found_photo
      except Exception as exc:
        return jsonify({"ok": False, "name": name, "error": str(exc)})

    if stats_out:
        MATCH_CACHE["player_stats_cache"][name] = stats_out
        return jsonify({"ok": True, "name": name, "stats": stats_out, "photoUrl": found_photo or MATCH_CACHE["player_photos"].get(name, "")})
    return jsonify({"ok": False, "name": name, "error": "No career stats found"})



@app.route("/api/debug_xi")
def debug_xi():
    return jsonify({
        "source_url": CONFIG["crex_url"],
        "team_counts": {k: len(v) for k, v in MATCH_CACHE["xi"].items()},
        "photo_count": len(MATCH_CACHE["player_photos"]),
        "profile_url_count": len(MATCH_CACHE["player_profile_urls"]),
        "xi": MATCH_CACHE["xi"],
    })


if __name__ == "__main__":
    threading.Thread(target=scraper_loop, daemon=True).start()
    print("[INFO] Auto-sync CREX server running on http://localhost:5000 (every 1s)")
    app.run(host="0.0.0.0", port=5000, debug=False)
