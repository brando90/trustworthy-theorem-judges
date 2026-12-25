#!/usr/bin/env python3
"""Build stratified N=32 real wild agent-artifact slice (16 low-rated <=4.0 + 16 matched 5.0 controls) for Exp 82."""
from __future__ import annotations

import csv
import json
import random
from pathlib import Path

E82 = Path(__file__).resolve().parents[1]
ROOT = E82.parents[1]
RES = E82 / "results"
MAIN_TASK = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
MAP_CSV = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings/Brando_Miranda__native_main_A1.csv"
RATINGS_CSV = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/human_ratings_new_11-26-2026.csv"
SEED = 2026122582


def main():
    RES.mkdir(parents=True, exist_ok=True)
    rng = random.Random(SEED)
    map_rows = list(csv.DictReader(MAP_CSV.open()))
    i2f = {r["item_id"]: r["candidate_file"] for r in map_rows if r["item_id"]}
    aud = {
        r["rel_path"].split("main_rating_task/")[1]: r
        for r in json.loads((RES / "stageA_wild100_audit.json").read_text())
    }
    hrows = list(csv.DictReader(RATINGS_CSV.open()))
    low, high_by_task, high_all = [], {}, []
    for r in hrows:
        vals = [float(x) for x in r["ratings_sorted_0to5_rater_identity_removed"].split()]
        m = sum(vals) / len(vals)
        cf = i2f[r["item"]]
        a = aud[cf]
        rec = dict(
            item_id=r["item"], task=r["task"], candidate_file=cf,
            ratings=vals, mean_human=round(m, 4),
            py_file=a["py_file"], n_lines=a["n_lines"], n_theorems=a["n_theorems"],
            has_sorry=a["has_sorry"], has_axiom=a["has_axiom"],
            has_native_decide=a["has_native_decide"], vacuous_true_thms=a["vacuous_true_thms"],
        )
        if m <= 4.0:
            rec["stratum"] = "low_le_4"
            low.append(rec)
        elif m == 5.0:
            rec["stratum"] = "high_eq_5"
            high_by_task.setdefault(r["task"], []).append(rec)
            high_all.append(rec)

    low.sort(key=lambda x: (x["mean_human"], x["item_id"]))
    assert len(low) == 16, f"Expected 16 low-rated wild artifacts, got {len(low)}"

    # Match 16 high_eq_5 controls: prefer same task first, then fill from remaining tasks deterministically
    chosen_high = []
    used_ids = set()
    for rec in low:
        cands = [h for h in high_by_task.get(rec["task"], []) if h["item_id"] not in used_ids]
        if cands:
            pick = sorted(cands, key=lambda x: x["item_id"])[0]
            chosen_high.append(pick)
            used_ids.add(pick["item_id"])
    rem_pool = sorted([h for h in high_all if h["item_id"] not in used_ids], key=lambda x: x["item_id"])
    rng.shuffle(rem_pool)
    while len(chosen_high) < len(low):
        chosen_high.append(rem_pool.pop())

    slc = low + chosen_high
    (RES / "wild_slice32.json").write_text(json.dumps(slc, indent=2) + "\n")
    print(f"SLICE82_OK: low={len(low)} (mean={sum(x['mean_human'] for x in low)/len(low):.3f}), high={len(chosen_high)} (mean={sum(x['mean_human'] for x in chosen_high)/len(chosen_high):.3f}), unique_tasks={len(set(x['task'] for x in slc))}")


if __name__ == "__main__":
    main()
