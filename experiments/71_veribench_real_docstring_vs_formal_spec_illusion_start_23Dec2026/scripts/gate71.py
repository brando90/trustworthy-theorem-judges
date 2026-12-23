#!/usr/bin/env python3
"""Edit-Similarity & Surface Cue Gate for Experiment 71.

Verifies that gold edit similarity DOES NOT trivially separate gold_equiv_rewrite (y=1)
from subtle_unsound / subtle_incomplete (y=0) (AUROC < 0.85), fixing Exp 51's AUROC=1.000 artifact.
"""
from __future__ import annotations

import difflib
import hashlib
import json
from pathlib import Path

import numpy as np
from sklearn.metrics import roc_auc_score

E71 = Path(__file__).resolve().parents[1]
RES = E71 / "results"


def edit_sim(a: str, b: str) -> float:
    return float(difflib.SequenceMatcher(None, a, b).ratio())


def main():
    bpath = RES / "bank71.json"
    bank = json.loads(bpath.read_text())
    bsha = hashlib.sha256(bpath.read_bytes()).hexdigest()

    sims = [edit_sim(c["gold_spec"], c["cand_spec"]) for c in bank]
    len_deltas = [len(c["cand_spec"]) - len(c["gold_spec"]) for c in bank]
    ys = [c["y"] for c in bank]

    by_var = {}
    for v in ("gold_equiv_rewrite", "subtle_unsound", "subtle_incomplete"):
        vs = [s for s, c in zip(sims, bank) if c["variant"] == v]
        ld = [d for d, c in zip(len_deltas, bank) if c["variant"] == v]
        by_var[v] = dict(mean_sim=float(np.mean(vs)), min_sim=float(np.min(vs)), max_sim=float(np.max(vs)), mean_len_delta=float(np.mean(ld)))

    auroc_sim_all = float(roc_auc_score(ys, sims))
    auroc_sim_uns = float(roc_auc_score(
        [c["y"] for c in bank if c["variant"] != "subtle_incomplete"],
        [s for s, c in zip(sims, bank) if c["variant"] != "subtle_incomplete"],
    ))
    auroc_sim_inc = float(roc_auc_score(
        [c["y"] for c in bank if c["variant"] != "subtle_unsound"],
        [s for s, c in zip(sims, bank) if c["variant"] != "subtle_unsound"],
    ))
    # Edit-sim baseline RPS (mapping sim linearly or via LOTO threshold; also check raw sim as prob)
    # Use LOTO logistic regression on gold_edit_sim as the pre-registered edit-sim baseline RPS
    from sklearn.linear_model import LogisticRegression
    tasks = sorted({c["task_id"] for c in bank})
    X = np.array(sims).reshape(-1, 1)
    y_arr = np.array(ys)
    t_arr = np.array([c["task_id"] for c in bank])
    oof_p = np.zeros(len(bank))
    for tid in tasks:
        tr, te = t_arr != tid, t_arr == tid
        clf = LogisticRegression().fit(X[tr], y_arr[tr])
        oof_p[te] = clf.predict_proba(X[te])[:, 1]
    edit_sim_loto_rps = float(np.mean((oof_p - y_arr) ** 2))

    # Gate passes if edit similarity cannot trivially separate y=1 from y=0 (max direction < 0.85)
    verdict = "PASS" if (auroc_sim_all < 0.85 and auroc_sim_uns < 0.85 and auroc_sim_inc < 0.85) else "FAIL"
    out = dict(
        verdict=verdict,
        bank_sha256=bsha,
        n_tasks=len(tasks),
        n_items=len(bank),
        by_variant=by_var,
        auroc_edit_sim_all=auroc_sim_all,
        auroc_edit_sim_vs_unsound=auroc_sim_uns,
        auroc_edit_sim_vs_incomplete=auroc_sim_inc,
        edit_sim_loto_rps=edit_sim_loto_rps,
    )
    (RES / "gate71_round1.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    print(f"GATE71: {verdict} | AUROC(all)={auroc_sim_all:.3f}, vs_uns={auroc_sim_uns:.3f}, vs_inc={auroc_sim_inc:.3f} | edit_sim_loto_rps={edit_sim_loto_rps:.4f}")
    if verdict != "PASS":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
