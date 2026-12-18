#!/usr/bin/env python3
"""Apply minted Palomar Registry IDs for Bundles 1, 2, and/or 3 directly to a local clone of
`google-deepmind/formal-conjectures` (`AUTHORS` + `@[category ..., formal_proof using lean4 at "..."]`).

Usage examples:
  # PR 1 (Bundles 1 & 2: 56 or 57 unlinked `research solved` declarations; pass --skip-green22 if PR 0 merged in-repo):
  python3 -B pr_patches/apply_palomar_ids_to_formal_conjectures.py \
      --fc-repo ~/Github/OtherRepos/formal-conjectures \
      --bundle1-id PALOMAR-2026-XX-XX-XXXXXX \
      --bundle2-id PALOMAR-2026-XX-XX-YYYYYY \
      --dry-run

  # PR 2 (Flagship Bundle 3: Colton's Conjecture OEIS A111291 `research open` -> `research solved` + asymptotic):
  python3 -B pr_patches/apply_palomar_ids_to_formal_conjectures.py \
      --fc-repo ~/Github/OtherRepos/formal-conjectures \
      --bundle3-id PALOMAR-2026-XX-XX-ZZZZZZ \
      --apply
"""
import argparse
import json
import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST_PATH = os.path.join(REPO_ROOT, "docs", "CROSSWALK_MANIFEST_v1.json")


def patch_authors(fc_repo: str, apply_changes: bool) -> bool:
    ap = os.path.join(fc_repo, "AUTHORS")
    txt = open(ap, encoding="utf-8").read()
    if "Jesse J. Shaffer I" in txt.splitlines():
        return False
    lines = txt.splitlines(keepends=True)
    out = []
    inserted = False
    for line in lines:
        if not inserted and line.strip() > "Jesse J. Shaffer I" and not line.startswith("#") and line.strip() != "Google LLC" and line.strip():
            out.append("Jesse J. Shaffer I\n")
            inserted = True
        out.append(line)
    if not inserted:
        out.append("Jesse J. Shaffer I\n")
    if apply_changes:
        open(ap, "w", encoding="utf-8").write("".join(out))
    return True


def patch_declaration(txt: str, short_decl: str, palomar_id: str, flip_open_to_solved: bool) -> tuple[str, bool]:
    url = f"https://palomar-registry.org/entry.html?id={palomar_id}"
    # Locate `@[category ...]` immediately preceding `theorem/lemma <short_decl>`
    pat = re.compile(
        r"(@\[category\s+[^\]]+\])(\s*(?:noncomputable\s+|protected\s+)*(?:theorem|lemma)\s+"
        + re.escape(short_decl)
        + r"\b)",
        re.M,
    )
    m = pat.search(txt)
    if not m:
        raise RuntimeError(f"Could not locate @[category ...] before `{short_decl}`")
    attr_block = m.group(1)
    if "formal_proof" in attr_block:
        return txt, False
    inner = attr_block[2:-1].rstrip()
    if flip_open_to_solved:
        inner = inner.replace("category research open", "category research solved")
    new_attr = f"@[{inner},\n  formal_proof using lean4 at\n    \"{url}\"]"
    for ln in new_attr.splitlines():
        if len(ln) > 100:
            raise RuntimeError(f"Line exceeds 100 chars ({len(ln)}): {ln}")
    new_txt = txt[:m.start(1)] + new_attr + txt[m.end(1):]
    return new_txt, True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fc-repo", required=True, help="Path to local formal-conjectures clone")
    ap.add_argument("--bundle1-id", default=None)
    ap.add_argument("--bundle2-id", default=None)
    ap.add_argument("--bundle3-id", default=None)
    ap.add_argument("--skip-green22", action="store_true", help="Skip Green22 lower_nine if submitted in-repo via PR 0")
    ap.add_argument("--apply", action="store_true", help="Write changes to --fc-repo (default is dry-run)")
    ap.add_argument("--dry-run", action="store_true", help="Preview changes without modifying --fc-repo")
    args = ap.parse_args()

    if not (args.bundle1_id or args.bundle2_id or args.bundle3_id):
        ap.error("Provide at least one of --bundle1-id, --bundle2-id, --bundle3-id")

    manifest = json.load(open(MANIFEST_PATH, encoding="utf-8"))
    write_mode = args.apply and not args.dry_run

    bundle_map = [
        ("Bundle1_PureDiscrete", args.bundle1_id),
        ("Bundle2_AnalyticAndGraph", args.bundle2_id),
        ("Bundle3_ColtonA111291", args.bundle3_id),
    ]

    patched_count = 0
    touched_files = set()
    for bkey, pid in bundle_map:
        if not pid:
            continue
        for entry in manifest["bundles"][bkey]["modules"]:
            uf = entry["upstream_file"]
            fp = os.path.join(args.fc_repo, uf)
            txt = open(fp, encoding="utf-8").read()
            changed_file = False
            for qthm in entry["theorems"]:
                if args.skip_green22 and qthm == "Green22.green_22.variants.lower_nine":
                    continue
                # Strip leading namespace prefix matching file namespace(s)
                short_decl = qthm.split(".", 1)[1] if "." in qthm else qthm
                flip = (bkey == "Bundle3_ColtonA111291" and short_decl == "colton_conjecture")
                txt, ok = patch_declaration(txt, short_decl, pid, flip_open_to_solved=flip)
                if ok:
                    patched_count += 1
                    changed_file = True
                    mode_tag = "APPLIED" if write_mode else "DRY-RUN"
                    extra = " [FLIPPED research open -> research solved]" if flip else ""
                    print(f"[{mode_tag}] {uf} :: {qthm} -> {pid}{extra}")
            if changed_file:
                touched_files.add(uf)
                if write_mode:
                    open(fp, "w", encoding="utf-8").write(txt)

    auth_changed = patch_authors(args.fc_repo, apply_changes=write_mode)
    print(f"\nSummary ({'APPLIED' if write_mode else 'DRY-RUN'}): {patched_count} declarations across {len(touched_files)} files; AUTHORS updated={auth_changed}.")


if __name__ == "__main__":
    main()
