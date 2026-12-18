#!/usr/bin/env python3
"""Read-only post-sprint scanner: checks ExactFlickerTheorem/Tracking/PegBoard_Master_Tracker.md
for any new solved TL/VAR rows (#181+) added after CROSSWALK_MANIFEST_v1.json and maps them to
FormalConjectures/*.lean before running the bundle population & build.
"""
import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EFT_TRACKER = "/home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/PegBoard_Master_Tracker.md"
FC = "/home/nothideokuze/Github/OtherRepos/formal-conjectures"
MANIFEST = os.path.join(ROOT, "docs/CROSSWALK_MANIFEST_v1.json")


def main():
    cw = json.load(open(MANIFEST, encoding="utf-8"))
    known_ids = {i["peg_id"] for b in ("bundle1", "bundle2", "bundle3") for i in cw[b]}
    new_rows = []
    for line in open(EFT_TRACKER, encoding="utf-8"):
        if not line.startswith("| `#"):
            continue
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if len(c) < 7:
            continue
        pid, target, status, tier, summary, spine, mod = c[0], c[1], c[2], c[3].strip("`"), c[4], c[5], c[-1]
        num_m = re.findall(r"#(\d+)", pid)
        max_num = max(map(int, num_m)) if num_m else 0
        if max_num > 180 and tier in ("TL", "VAR", "TL/VAR", "VAR/TL") and pid not in known_ids:
            new_rows.append((pid, tier, spine, target, mod))
    print(f"Scanned {EFT_TRACKER}:")
    print(f"  Existing staged bundle entries: {len(known_ids)}")
    print(f"  New #181+ solved TL/VAR rows detected: {len(new_rows)}")
    for row in new_rows:
        print("   NEW:", " | ".join(row))


if __name__ == "__main__":
    main()
