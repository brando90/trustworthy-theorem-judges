#!/usr/bin/env python3
"""Render the 225-request old-set H2 JSONL into /tmp/exp45_requests_h2_old75_r3.jsonl.

Follows the exact hash-pinned recipe in plan/helpers/h3.md (read-only reference; never commits old solver code):
  - Verifies vb100 inputs/items.jsonl SHA-256 = ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c
  - Verifies rendered 225-line JSONL SHA-256 = d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from pathlib import Path

# A clean, pinned VeriBench export can also be used outside SNAP.
VB100_DIR = Path(os.environ.get(
    "TTJ_VB100_DIR",
    "/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test",
))
EXPECTED_ITEMS_SHA = "ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c"
EXPECTED_RENDERED_SHA = "d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483"
DEFAULT_OUT = Path("/tmp/exp45_requests_h2_old75_r3.jsonl")


def render_requests(out_path: Path = DEFAULT_OUT) -> dict:
    # Safety guard: never write old solver source code inside the git repo!
    repo_root = Path(__file__).resolve().parents[3]
    try:
        out_path.resolve().relative_to(repo_root)
        raise RuntimeError(f"Refusing to write old solver source text inside repository: {out_path}")
    except ValueError:
        pass

    items_path = VB100_DIR / "inputs/items.jsonl"
    act_items_sha = hashlib.sha256(items_path.read_bytes()).hexdigest()
    if act_items_sha != EXPECTED_ITEMS_SHA:
        raise RuntimeError(f"items.jsonl SHA-256 mismatch: expected {EXPECTED_ITEMS_SHA}, got {act_items_sha}")

    old_cwd = Path.cwd()
    scripts_str = str(VB100_DIR / "scripts")
    if scripts_str not in sys.path:
        sys.path.insert(0, scripts_str)
    try:
        os.chdir(VB100_DIR)
        import prompts  # type: ignore

        items = sorted(
            (json.loads(line) for line in items_path.read_text().splitlines() if line.strip()),
            key=lambda r: r["item"],
        )
        if len(items) != 75:
            raise RuntimeError(f"Expected 75 items, got {len(items)}")

        lines: list[str] = []
        for it in items:
            cand_path = VB100_DIR / it["candidate_path"]
            cand_text = cand_path.read_text()
            cname = os.path.basename(it["candidate_path"])
            system_txt, user_txt = prompts.render("H2_human_mirror_conventions_demos", it, cand_text, cname)
            for rep in (1, 2, 3):
                row = {
                    "id": f"{it['item']}#r{rep}",
                    "item": it["item"],
                    "task": it["task"],
                    "split": it["split"],
                    "repeat": rep,
                    "system": system_txt,
                    "user": user_txt,
                }
                lines.append(json.dumps(row, ensure_ascii=False))
    finally:
        os.chdir(old_cwd)

    payload_bytes = ("\n".join(lines) + "\n").encode("utf-8")
    act_rendered_sha = hashlib.sha256(payload_bytes).hexdigest()
    if act_rendered_sha != EXPECTED_RENDERED_SHA:
        raise RuntimeError(
            f"Rendered JSONL SHA-256 mismatch: expected {EXPECTED_RENDERED_SHA}, got {act_rendered_sha}"
        )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(payload_bytes)
    return {
        "out_path": str(out_path),
        "n_requests": len(lines),
        "items_sha256": act_items_sha,
        "rendered_sha256": act_rendered_sha,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = ap.parse_args()
    info = render_requests(args.out)
    print(json.dumps(info, indent=2))


if __name__ == "__main__":
    main()
