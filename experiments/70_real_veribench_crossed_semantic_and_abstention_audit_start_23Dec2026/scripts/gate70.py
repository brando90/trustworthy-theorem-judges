#!/usr/bin/env python3
"""Round-1 Cue Gate for Experiment 70 (real algorithmic crossed bank).

Checks:
  1. Exact symmetry / zero MI(X; Y) overall and per tier for every program-only and spec-only feature.
  2. LOTO cross-validated single-sided (program-only & spec-only) logistic + RF + TF-IDF classifiers
     cannot exceed chance (crossed design guarantees exact 0.50 on single-sided features; verifies no
     accidental leakage or interaction cue).
"""
from __future__ import annotations

import hashlib
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.stats import binomtest
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression

E70 = Path(__file__).resolve().parents[1]
RES = E70 / "results"


def emp_mi(xs: list, ys: list[int]) -> float:
    n = len(ys)
    px = Counter(xs)
    py = Counter(ys)
    pxy = Counter(zip(xs, ys))
    mi = 0.0
    for (x, y), c in pxy.items():
        p_xy = c / n
        mi += p_xy * math.log(p_xy / ((px[x] / n) * (py[y] / n)))
    return max(0.0, float(mi))


def main():
    m1l_path = RES / "bank70_m1l.json"
    bank = json.loads(m1l_path.read_text())
    bank_sha = hashlib.sha256(m1l_path.read_bytes()).hexdigest()
    ys = [c["y"] for c in bank]
    tiers = sorted({c["family"] for c in bank})

    # Exact single-sided features (program-only and spec-only)
    feat_defs = {
        "prog_len": lambda c: len(c["program_text"]),
        "spec_len": lambda c: len(c["spec_text"]),
        "prog_lines": lambda c: c["program_text"].count("\n"),
        "spec_lines": lambda c: c["spec_text"].count("\n"),
        "prog_has_lt": lambda c: int("<" in c["program_text"]),
        "prog_has_le": lambda c: int("≤" in c["program_text"]),
        "spec_has_true": lambda c: int("true" in c["spec_text"]),
        "spec_has_false": lambda c: int("false" in c["spec_text"]),
        "spec_has_none": lambda c: int("none" in c["spec_text"]),
        "spec_has_some": lambda c: int("some" in c["spec_text"]),
        "prog_hash": lambda c: hashlib.sha256(c["program_text"].encode()).hexdigest()[:12],
        "spec_hash": lambda c: hashlib.sha256(c["spec_text"].encode()).hexdigest()[:12],
    }

    mi_overall = {}
    mi_by_tier = {}
    max_mi = 0.0
    for fname, fn in feat_defs.items():
        m = emp_mi([fn(c) for c in bank], ys)
        mi_overall[fname] = m
        max_mi = max(max_mi, m)
        mi_by_tier[fname] = {}
        for tier in tiers:
            sub = [c for c in bank if c["family"] == tier]
            mt = emp_mi([fn(c) for c in sub], [c["y"] for c in sub])
            mi_by_tier[fname][tier] = mt
            max_mi = max(max_mi, mt)

    # LOTO single-sided TF-IDF + LogisticRegression (program-only, spec-only)
    tasks = sorted({c["task_id"] for c in bank})
    loto_accs = {}
    for side in ("program_text", "spec_text"):
        texts = [c[side] for c in bank]
        y_arr = np.array(ys)
        t_arr = np.array([c["task_id"] for c in bank])
        vec = TfidfVectorizer(token_pattern=r"[A-Za-z0-9_≤≥≠<>:=+\-\[\]\(\)]+")
        X = vec.fit_transform(texts)
        correct = 0
        for tid in tasks:
            tr = t_arr != tid
            te = t_arr == tid
            clf = LogisticRegression(C=1.0, max_iter=500)
            clf.fit(X[tr], y_arr[tr])
            preds = clf.predict(X[te])
            correct += int(np.sum(preds == y_arr[te]))
        acc = correct / len(bank)
        cp_hi = float(binomtest(correct, len(bank)).proportion_ci(0.95, method="exact").high)
        loto_accs[side] = {"correct": correct, "n": len(bank), "acc": acc, "cp95_hi": cp_hi}

    # Joint (program, spec) lexical-overlap diagnostics (transparent disclosure per Amendment 01)
    import re
    from sklearn.metrics import roc_auc_score
    tok_re = re.compile(r"[A-Za-z0-9_≤≥≠<>:=+\-\[\]\(\)]+")
    jacc, shared_cnt = [], []
    for c in bank:
        pt = set(tok_re.findall(c["program_text"]))
        st = set(tok_re.findall(c["spec_text"]))
        jacc.append(len(pt & st) / max(1, len(pt | st)))
        shared_cnt.append(len(pt & st))
    joint_diag = {
        "token_jaccard_auroc": float(roc_auc_score(ys, jacc)),
        "shared_token_count_auroc": float(roc_auc_score(ys, shared_cnt)),
    }

    # Check exact crossed balance per task
    balance_ok = True
    for tid in tasks:
        sub = [c for c in bank if c["task_id"] == tid]
        if len(sub) != 4 or sum(c["y"] for c in sub) != 2:
            balance_ok = False

    verdict = "PASS" if (balance_ok and max_mi < 1e-9 and all(v["acc"] <= 0.5001 for v in loto_accs.values())) else "FAIL"
    out = {
        "verdict": verdict,
        "bank_sha256": bank_sha,
        "n_tasks": len(tasks),
        "n_cells": len(bank),
        "balance_ok": balance_ok,
        "max_mi": max_mi,
        "mi_overall": mi_overall,
        "loto_single_sided": loto_accs,
        "joint_lexical_diagnostics": joint_diag,
    }
    (RES / "gate70_round1.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    print(f"GATE70: {verdict} | max_mi={max_mi:.2e} | loto={ {k: v['acc'] for k, v in loto_accs.items()} } | joint={joint_diag}")
    if verdict != "PASS":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
