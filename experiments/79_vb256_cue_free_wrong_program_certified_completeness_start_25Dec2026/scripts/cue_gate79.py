#!/usr/bin/env python3
"""Exp 79 Fail-Closed Round-1 Nested-LOTO Full Lexical & Operator-Delta Cue Gate (before any LLM call)."""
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

E79 = Path(__file__).resolve().parents[1]
RES = E79 / "results"


def levenshtein_sim(a: str, b: str) -> float:
    if a == b:
        return 1.0
    m, n = len(a), len(b)
    if m == 0 or n == 0:
        return 0.0
    dp = list(range(n + 1))
    for i in range(1, m + 1):
        prev, dp[0] = dp[0], i
        for j in range(1, n + 1):
            cur = dp[j]
            cost = 0 if a[i - 1] == b[j - 1] else 1
            dp[j] = min(dp[j] + 1, dp[j - 1] + 1, prev + cost)
            prev = cur
    return 1.0 - dp[n] / max(m, n)


def tok_set(s: str) -> set[str]:
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*|[0-9]+|[≤≥<>↔→∧∨¬=≠]+", s))


def count_ops(s: str) -> dict[str, int]:
    return dict(
        neg=s.count("¬") + s.count("≠") + len(re.findall(r"\bNot\b", s)),
        conj=s.count("∧"),
        imp=s.count("→"),
        iff=s.count("↔"),
    )


def loto_clf(X: np.ndarray, y: np.ndarray, tasks: list[str], kind: str) -> dict:
    t_arr = np.array(tasks)
    uniq = sorted(set(tasks))
    p_oof = np.zeros(len(y))
    for t in uniq:
        tr, te = t_arr != t, t_arr == t
        sc = StandardScaler().fit(X[tr])
        Xtr, Xte = sc.transform(X[tr]), sc.transform(X[te])
        if kind == "logreg":
            clf = LogisticRegression(C=1.0, max_iter=1000, random_state=20261225)
        else:
            clf = RandomForestClassifier(n_estimators=200, max_depth=3, random_state=20261225)
        clf.fit(Xtr, y[tr])
        p_oof[te] = clf.predict_proba(Xte)[:, 1]
    rps = float(np.mean((p_oof - y) ** 2))
    auroc = float(roc_auc_score(y, p_oof))
    return dict(rps=rps, auroc=auroc)


def main():
    bank = json.loads((RES / "bank79.json").read_text())
    y = np.array([it["y"] for it in bank], dtype=int)
    tasks = [it["task_id"] for it in bank]

    max_abs_deltas = {k: 0 for k in ("neg", "conj", "imp", "iff")}
    X_sim, X_gf, X_full = [], [], []
    for it in bank:
        g = it["post_gold_expr"]
        c = it["post_cand_expr"]
        og, oc = count_ops(g), count_ops(c)
        for k in max_abs_deltas:
            max_abs_deltas[k] = max(max_abs_deltas[k], abs(oc[k] - og[k]))
        seq = difflib.SequenceMatcher(None, g, c).ratio()
        lev = levenshtein_sim(g, c)
        tg, tc = tok_set(g), tok_set(c)
        jac = len(tg & tc) / max(1, len(tg | tc))
        len_d = len(c) - len(g)
        tok_d = len(tc) - len(tg)
        X_sim.append([seq, lev, jac])
        X_gf.append([oc["neg"], oc["conj"], oc["imp"], oc["iff"], len(c), len(tc)])
        X_full.append([
            seq, lev, jac,
            oc["neg"] - og["neg"], oc["conj"] - og["conj"],
            oc["imp"] - og["imp"], oc["iff"] - og["iff"],
            len_d, tok_d,
        ])
    X_sim = np.array(X_sim, dtype=float)
    X_gf = np.array(X_gf, dtype=float)
    X_full = np.array(X_full, dtype=float)

    res = dict(
        n_items=len(bank),
        n_tasks=len(set(tasks)),
        const_rps=float(np.mean((np.mean(y) - y) ** 2)),
        max_abs_op_deltas=max_abs_deltas,
        loto_gold_free_logreg=loto_clf(X_gf, y, tasks, "logreg"),
        loto_gold_free_rf=loto_clf(X_gf, y, tasks, "rf"),
        loto_sim_only_logreg=loto_clf(X_sim, y, tasks, "logreg"),
        loto_sim_only_rf=loto_clf(X_sim, y, tasks, "rf"),
        loto_full_lexical_logreg=loto_clf(X_full, y, tasks, "logreg"),
        loto_full_lexical_rf=loto_clf(X_full, y, tasks, "rf"),
    )
    (RES / "cue_gate79.json").write_text(json.dumps(res, indent=2, allow_nan=False) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
