# ... existing code ...
# In-memory cache for fetched player profiles (keyed by uppercase player name)
PLAYER_PROFILE_CACHE = {}

# Tracks per-batter boundary fallback counts (4s & 6s) from ball-by-ball run deltas
BATTER_BOUNDARY_STATE = {}

JUNK_WORDS = {
# ... existing code ...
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
        BATTER_BOUNDARY_STATE.clear()
        data["xi"] = {}
        data["playerPhotos"] = {}
        data["playerStats"] = {}
# ... existing code ...
        m = re.search(r"(\d{1,3})\s*\((\d{1,3})\)", (stat_el.get_text(" ", strip=True) if stat_el else row_txt))
        if m:
            r, b = int(m.group(1)), int(m.group(2))
            sr = f"{(r / b * 100):.2f}" if b > 0 else "0.00"
        m4 = re.search(r"(?:4s?|fours?)\s*[:\-]?\s*(\d+)", row_txt, re.I)
        m6 = re.search(r"(?:6s?|sixes?)\s*[:\-]?\s*(\d+)", row_txt, re.I)
        if m4:
            fours = int(m4.group(1))
        if m6:
            sixes = int(m6.group(1))
        if fours == 0 and sixes == 0:
            # Check trailing numeric columns in mini-scorecard rows (e.g., "Name 24 (15) 3 1 160.00")
            after_rb = row_txt[m.end():] if m else row_txt
            nums = re.findall(r"\b\d+(?:\.\d+)?\b", after_rb)
            if len(nums) >= 2 and nums[0].isdigit() and nums[1].isdigit():
                c4, c6 = int(nums[0]), int(nums[1])
                if c4 <= 50 and c6 <= 40 and (c4 * 4 + c6 * 6) <= r:
                    fours, sixes = c4, c6
        purl = (get_img_url(img_el) if is_player_photo_url(get_img_url(img_el)) else "") or lookup_photo(nm_clean)
# ... existing code ...
    # 11. Live Scorecard tables
    bat_table_rows, bowl_table_rows = [], []
    bat_boundary_map = {}
    not_out_boundaries = []

    def norm_bat_key(name_str):
        return re.sub(r"[^A-Z0-9\s]", "", str(name_str or "").replace("*", "").upper()).strip()

    for tr in soup.select("table tr"):
        tds = [td.get_text(" ", strip=True) for td in tr.select("td")]
        if not tds:
            continue
        header_check = " ".join(tds[:3]).upper()
        if any(h in header_check for h in ("BATTER", "BATSMAN", "BOWLER", "EXTRAS", "TOTAL")):
            continue
        if len(tds) >= 5 and re.match(r"^[\d.]+$", tds[1] or ""):
            bowl_table_rows.append([tds[0], tds[1], tds[2], tds[3], tds[4], tds[5] if len(tds) > 5 else "--"])
            continue

        # Parse full batting scorecard tables:
        # Format A: [Batter, Dismissal, R, B, 4s, 6s, SR] (len >= 6)
        # Format B: [Batter, R, B, 4s, 6s, SR] (len >= 5, no dismissal col)
        # Format C: [Batter, Dismissal, R(B), ...] (len >= 3)
        raw_batter = tds[0]
        clean_batter = raw_batter.replace("*", "").strip()
        if not is_valid_player_name(clean_batter):
            continue

        if len(tds) >= 6 and tds[2].isdigit() and tds[3].isdigit():
            r_v, b_v = int(tds[2]), int(tds[3])
            f_v = int(tds[4]) if tds[4].isdigit() else 0
            s_v = int(tds[5]) if tds[5].isdigit() else 0
            dism_txt = tds[1] or ""
            is_not_out = ("*" in raw_batter) or ("not out" in dism_txt.lower()) or ("batting" in dism_txt.lower()) or (dism_txt == "")
            bat_table_rows.append([raw_batter, "NOT OUT" if is_not_out else dism_txt, "", f"{r_v} ({b_v})", is_not_out])
            b_entry = {"fours": f_v, "sixes": s_v, "runs": r_v, "balls": b_v, "not_out": is_not_out}
            bat_boundary_map[norm_bat_key(clean_batter)] = b_entry
            if is_not_out:
                not_out_boundaries.append(b_entry)
        elif len(tds) >= 5 and tds[1].isdigit() and tds[2].isdigit():
            r_v, b_v = int(tds[1]), int(tds[2])
            f_v = int(tds[3]) if tds[3].isdigit() else 0
            s_v = int(tds[4]) if tds[4].isdigit() else 0
            is_not_out = ("*" in raw_batter)
            bat_table_rows.append([raw_batter, "NOT OUT" if is_not_out else "", "", f"{r_v} ({b_v})", is_not_out])
            b_entry = {"fours": f_v, "sixes": s_v, "runs": r_v, "balls": b_v, "not_out": is_not_out}
            bat_boundary_map[norm_bat_key(clean_batter)] = b_entry
            if is_not_out:
                not_out_boundaries.append(b_entry)
        elif len(tds) >= 3 and re.search(r"\d+", tds[2] or ""):
            is_not_out = ("*" in raw_batter) or ("not out" in (tds[1] or "").lower()) or ("*" in (tds[2] or ""))
            bat_table_rows.append([raw_batter, "NOT OUT" if is_not_out else (tds[1] or ""), "", tds[2], is_not_out])

    def lookup_table_boundaries(bat_name, slot_idx):
        key = norm_bat_key(bat_name)
        if not key:
            return None
        if key in bat_boundary_map:
            return bat_boundary_map[key]
        parts = key.split()
        last = parts[-1] if parts else key
        for k, v in bat_boundary_map.items():
            if key in k or k in key or (len(last) >= 4 and k.endswith(last)):
                return v
        if slot_idx < len(not_out_boundaries):
            return not_out_boundaries[slot_idx]
        return None

    for idx_b, slot_k in enumerate(("bat1", "bat2")):
        b_obj = data.get(slot_k)
        if not b_obj or not is_valid_player_name(b_obj.get("name", "")):
            continue
        tbl_b = lookup_table_boundaries(b_obj["name"], idx_b)
        if tbl_b:
            b_obj["fours"] = max(int(b_obj.get("fours") or 0), tbl_b["fours"])
            b_obj["sixes"] = max(int(b_obj.get("sixes") or 0), tbl_b["sixes"])

        # Intelligent delta fallback: track runs/balls delta per batter so 4s/6s update immediately on boundary balls
        b_key = norm_bat_key(b_obj["name"])
        cur_r = int(b_obj.get("runs") or 0)
        cur_b = int(b_obj.get("balls") or 0)
        dom_4 = int(b_obj.get("fours") or 0)
        dom_6 = int(b_obj.get("sixes") or 0)
        st = BATTER_BOUNDARY_STATE.get(b_key)
        if st is None or cur_r < st["runs"] or cur_b < st["balls"]:
            st = {"runs": cur_r, "balls": cur_b, "fours": dom_4, "sixes": dom_6}
        else:
            dr = cur_r - st["runs"]
            db = cur_b - st["balls"]
            st["fours"] = max(st["fours"], dom_4)
            st["sixes"] = max(st["sixes"], dom_6)
            if db == 1 and dr == 4 and dom_4 == 0:
                st["fours"] += 1
            elif db == 1 and dr == 6 and dom_6 == 0:
                st["sixes"] += 1
            st["runs"] = cur_r
            st["balls"] = cur_b
        BATTER_BOUNDARY_STATE[b_key] = st
        b_obj["fours"] = st["fours"]
        b_obj["sixes"] = st["sixes"]

    if bat_table_rows:
# ... existing code ...
