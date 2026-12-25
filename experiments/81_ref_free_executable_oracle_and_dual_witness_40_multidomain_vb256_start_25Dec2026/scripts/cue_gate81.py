#!/usr/bin/env python3
"""Expanded 16-feature Outer-LOTO Cue Gate for Experiment 81 (includes 0+, +0, const=var, var=const)."""
from __future__ import annotations

import difflib
import json
import re
from pathlib import Path

import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import roc_auc_score
from sklearn.preprocessing import StandardScaler

E81 = Path(__file__).resolve().parents[1]
RES = E81 / "results"


def count_ops(s: str) -> dict[str, int]:
    return dict(
        neg=s.count("¬") + s.count("≠"),
        conj=s.count("∧"),
        disj=s.count("∨"),
        imp=s.count("→"),
        iff=s.count("↔"),
        le=s.count("≤"),
        lt=s.count("<"),
        ge=s.count("≥"),
        gt=s.count(">"),
        rev_fn_eq=len(re.findall(r"\b(?:true|false|\d+)\s*=\s*f\b", s)),
        zero_plus=len(re.findall(r"\b0\s*\+", s)),
        plus_zero=len(re.findall(r"\+\s*0\b", s)),
        const_eq_var=len(re.findall(r"\b(?:true|false|\d+)\s*=\s*[a-zA-Z_]\w*\b", s)),
        var_eq_const=len(re.findall(r"\b[a-zA-Z_]\w*\s*=\s*(?:true|false|\d+)\b", s)),
    )


def outer_loto(X: np.ndarray, y: np.ndarray, tasks: list[str], kind: str) -> dict:
    uniq = sorted(set(tasks))
    p_oof = np.zeros(len(y), dtype=float)
    for tid in uniq:
        tr = np.array([t != tid for t in tasks])
        te = ~tr
        if kind == "logreg":
            sc = StandardScaler().fit(X[tr])
            clf = LogisticRegression(C=1.0, max_iter=1000, random_state=42).fit(sc.transform(X[tr]), y[tr])
            p_oof[te] = clf.predict_proba(sc.transform(X[te]))[:, 1]
        else:
            clf = RandomForestClassifier(n_estimators=200, max_depth=3, random_state=42).fit(X[tr], y[tr])
            p_oof[te] = clf.predict_proba(X[te])[:, 1]
    task_rps = {}
    for tid in uniq:
        m = np.array([t == tid for t in tasks])
        task_rps[tid] = float(np.mean((p_oof[m] - y[m]) ** 2))
    return dict(
        rps=float(np.mean(list(task_rps.values()))),
        auroc=float(roc_auc_score(y, p_oof)),
        task_rps=task_rps,
    )


def main():
    bank = json.loads((RES / "bank81.json").read_text())
    y = np.array([int(it["y"]) for it in bank])
    tasks = [it["task_id"] for it in bank]
    const_rps = float(np.mean((y.mean() - y) ** 2))

    op_keys = list(count_ops("").keys())
    max_abs_deltas = {k: 0 for k in op_keys}
    gf_rows, sim_rows, full_rows = [], [], []
    for it in bank:
        cg = count_ops(it["post_gold"])
        cc = count_ops(it["post_cand"])
        for k in op_keys:
            max_abs_deltas[k] = max(max_abs_deltas[k], abs(cc[k] - cg[k]))
        cand_s = it["cand_spec"]
        gold_s = it["gold_spec"]
        gf = [cc[k] for k in op_keys] + [len(cand_s), len(cand_s.split())]
        sim = [
            difflib.SequenceMatcher(None, gold_s, cand_s).ratio(),
            len(cand_s) - len(gold_s),
            len(cand_s.split()) - len(gold_s.split()),
        ]
        deltas = [cc[k] - cg[k] for k in op_keys]
        gf_rows.append(gf)
        sim_rows.append(sim)
        full_rows.append(gf + sim + deltas)

    X_gf, X_sim, X_full = np.array(gf_rows, float), np.array(sim_rows, float), np.array(full_rows, float)
    out = dict(
        n_items=len(bank), n_tasks=len(set(tasks)), const_rps=const_rps,
        max_abs_op_deltas=max_abs_deltas,
        outer_loto_gold_free_16f_logreg=outer_loto(X_gf, y, tasks, "logreg"),
        outer_loto_gold_free_16f_rf=outer_loto(X_gf, y, tasks, "rf"),
        outer_loto_sim_only_rf=outer_loto(X_sim, y, tasks, "rf"),
        outer_loto_full_lexical_rf=outer_loto(X_full, y, tasks, "rf"),
    )
    (RES / "cue_gate81.json").write_text(json.dumps(out, indent=2) + "\n")
    print("CUE_GATE81_OK")
    print("const_rps:", round(const_rps, 4))
    print("max_abs_op_deltas:", max_abs_deltas)
    for k in ("outer_loto_gold_free_16f_logreg", "outer_loto_gold_free_16f_rf", "outer_loto_sim_only_rf", "outer_loto_full_lexical_rf"):
        print(f"  {k}: RPS={out[k]['rps']:.4f} AUROC={out[k]['auroc']:.4f}")


if __name__ == "__main__":
    main()
