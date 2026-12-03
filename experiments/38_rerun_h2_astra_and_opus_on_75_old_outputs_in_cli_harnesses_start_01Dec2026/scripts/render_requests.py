#!/usr/bin/env python3
"""Experiment 38: render the 225 frozen H2 requests (75 old outputs x 3 repeats) into /tmp.

Output stays outside Git (old solver source text). Verifies the PREREG SHA-256 pins.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
from pathlib import Path

VB = Path("/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test")
ITEMS_SHA = "ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c"
OUT_SHA = "d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483"
RUBRIC = "H2_human_mirror_conventions_demos"


def main(out: str = "/tmp/requests_h2_old75_r3.jsonl") -> None:
    items_path = VB / "inputs" / "items.jsonl"
    got = hashlib.sha256(items_path.read_bytes()).hexdigest()
    assert got == ITEMS_SHA, f"items.jsonl sha256 mismatch: {got}"
    sys.path.insert(0, str(VB / "scripts"))
    os.chdir(VB)
    import prompts  # noqa: E402

    items = sorted((json.loads(l) for l in items_path.read_text().splitlines() if l.strip()), key=lambda r: r["item"])
    assert len(items) == 75 and len({it["task"] for it in items}) == 25
    lines = []
    for it in items:
        cand = Path(it["candidate_path"]).read_text()
        cname = os.path.basename(it["candidate_path"])
        system, user = prompts.render(RUBRIC, it, cand, cname)
        for rep in (1, 2, 3):
            row = {"id": f"{it['item']}#r{rep}", "item": it["item"], "task": it["task"], "split": it["split"],
                   "repeat": rep, "system": system, "user": user}
            lines.append(json.dumps(row, ensure_ascii=False))
    data = ("\n".join(lines) + "\n").encode()
    sha = hashlib.sha256(data).hexdigest()
    Path(out).write_bytes(data)
    print(f"wrote {out}: {len(lines)} rows sha256={sha} match={sha == OUT_SHA}")
    if sha != OUT_SHA:
        raise SystemExit("rendered JSONL sha256 does not match PREREG pin")


if __name__ == "__main__":
    main(*sys.argv[1:])
