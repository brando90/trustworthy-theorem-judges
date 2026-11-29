#!/usr/bin/env python3
"""Targeted error analysis of the candidate-fsc-v1 old-cohort level bias.

Reads the frozen per-artifact forecasts. Does not refit the judge.
"""
from __future__ import annotations

import csv
import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

EXP29 = Path(__file__).resolve().parents[2] / (
    "29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
)
PRED = EXP29 / "candidate_judge_v1/per_artifact_predictions.csv"
ART = EXP29 / "data_11-27-2026/artifacts_11-27-2026.csv"
OUT = Path(__file__).resolve().parents[1] / "results"
SCORES = np.arange(6, dtype=float)
SEED = 20261127
DRAWS = 10000
FEATURES = [
    "astra", "opus", "h4_astra", "h4_argon", "h4_opus",
    "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity",
]


def load_rows():
    preds = list(csv.DictReader(PRED.open()))
    arts = {row["item"]: row for row in csv.DictReader(ART.open())}
    if len(preds) != 175 or len(arts) != 175:
        raise RuntimeError((len(preds), len(arts)))
    for row in preds:
        src = arts[row["item"]]
        row["task"] = src["task"]
        row["set"] = src["set"]
        for key in FEATURES:
            row[key] = float(src[key])
        row["human_mean"] = float(row["human_mean"])
        row["judge_mean"] = float(row["judge_mean"])
        row["residual"] = float(row["residual_judge_minus_human"])
        row["P"] = np.array([float(row[f"human_p{k}"]) for k in range(6)])
        row["Q"] = np.array([float(row[f"judge_p{k}"]) for k in range(6)])
    return preds


def rps(P, Q):
    pc = np.cumsum(P, axis=-1)[..., :5]
    qc = np.cumsum(Q, axis=-1)[..., :5]
    return np.mean((qc - pc) ** 2 + pc * (1.0 - pc), axis=-1)


def ce(P, Q):
    return -np.sum(np.where(P > 0, P * np.log(np.where(Q > 0, Q, 1.0)), 0.0), axis=-1)


def tvd(P, Q):
    return 0.5 * np.abs(P - Q).sum(axis=-1)


def tilt(q, target_mean):
    """Exponential tilt of q toward a target mean on {0,1,2,3,4,5}. Closest in KL."""
    q = np.maximum(np.asarray(q, dtype=float), 1e-12)
    q = q / q.sum()
    current = float(q @ SCORES)
    if abs(current - target_mean) < 1e-10:
        return q
    lo, hi = float(SCORES[q > 0].min()), float(SCORES[q > 0].max())
    target = float(np.clip(target_mean, lo + 1e-8, hi - 1e-8))

    def mean_at(lam):
        tilted = q * np.exp(lam * SCORES)
        tilted = tilted / tilted.sum()
        return float(tilted @ SCORES) - target

    # If the target is outside the open interval the clip already handled it.
    grid = np.linspace(-20, 20, 9)
    vals = [mean_at(x) for x in grid]
    a = b = None
    for left, right, vl, vr in zip(grid[:-1], grid[1:], vals[:-1], vals[1:]):
        if vl == 0:
            a = b = left
            break
        if vl * vr < 0:
            a, b = left, right
            break
    if a is None:
        lam = -20.0 if mean_at(-20) > 0 else 20.0
    elif a == b:
        lam = a
    else:
        lam = float(brentq(mean_at, a, b))
    out = q * np.exp(lam * SCORES)
    return out / out.sum()


def task_bootstrap_mean(tasks, values):
    tasks = np.asarray(tasks)
    values = np.asarray(values, dtype=float)
    uniq = np.array(sorted(set(tasks.tolist())))
    groups = [np.where(tasks == t)[0] for t in uniq]
    rng = np.random.default_rng(SEED)
    point = float(values.mean())
    acc = np.empty(DRAWS)
    n = len(uniq)
    for b in range(DRAWS):
        pick = rng.integers(0, n, n)
        idx = np.concatenate([groups[i] for i in pick])
        acc[b] = float(values[idx].mean())
    return {
        "point": point,
        "ci95": [float(np.percentile(acc, 2.5)), float(np.percentile(acc, 97.5))],
        "p_le0": float((1 + np.sum(acc <= 0.0)) / (DRAWS + 1)),
        "draws": DRAWS,
        "seed": SEED,
        "n_artifacts": int(len(values)),
        "n_tasks": int(n),
    }


def bin_human(rows, edges):
    out = []
    pairs = list(zip(edges[:-1], edges[1:]))
    for i, (lo, hi) in enumerate(pairs):
        last = i == len(pairs) - 1
        take = [
            r for r in rows
            if r["human_mean"] >= lo and (r["human_mean"] < hi or (last and r["human_mean"] <= hi))
        ]
        if not take:
            out.append({"lo": lo, "hi": hi, "n": 0})
            continue
        resid = np.array([r["residual"] for r in take])
        human = np.array([r["human_mean"] for r in take])
        judge = np.array([r["judge_mean"] for r in take])
        out.append({
            "lo": lo,
            "hi": hi,
            "n": len(take),
            "mean_human": float(human.mean()),
            "mean_judge": float(judge.mean()),
            "mean_residual": float(resid.mean()),
            "share_of_residual_sum": float(resid.sum()),
        })
    total = sum(block.get("share_of_residual_sum", 0.0) for block in out)
    for block in out:
        if block["n"] and total != 0:
            block["share_of_residual_sum"] = block["share_of_residual_sum"] / total
        elif block["n"]:
            block["share_of_residual_sum"] = 0.0
    return out


def pearson(x, y):
    x = np.asarray(x, dtype=float)
    y = np.asarray(y, dtype=float)
    if np.std(x) == 0 or np.std(y) == 0:
        return None
    return float(np.corrcoef(x, y)[0, 1])


def cohort_block(rows):
    P = np.stack([r["P"] for r in rows])
    Q = np.stack([r["Q"] for r in rows])
    human = np.array([r["human_mean"] for r in rows])
    judge = np.array([r["judge_mean"] for r in rows])
    resid = judge - human
    mse = float(np.mean(resid ** 2))
    bias = float(resid.mean())
    # One shared level correction: move every forecast mean by -bias, then tilt.
    Qt = np.stack([tilt(q, float(m - bias)) for q, m in zip(Q, judge)])
    # Oracle mean match: each forecast mean equals that artifact's human mean.
    Qo = np.stack([tilt(q, float(m)) for q, m in zip(Q, human)])
    return {
        "n_artifacts": len(rows),
        "n_tasks": len({r["task"] for r in rows}),
        "bias": task_bootstrap_mean([r["task"] for r in rows], resid),
        "mae": float(np.mean(np.abs(resid))),
        "mse_of_means": mse,
        "bias_squared": bias ** 2,
        "fraction_of_mse_that_is_bias_squared": (bias ** 2) / mse if mse else None,
        "n_positive_residual": int(np.sum(resid > 0)),
        "mean_residual_human_below_3": float(resid[human < 3].mean()) if np.any(human < 3) else None,
        "n_human_below_3": int(np.sum(human < 3)),
        "mean_residual_human_at_least_3": float(resid[human >= 3].mean()) if np.any(human >= 3) else None,
        "n_human_at_least_3": int(np.sum(human >= 3)),
        "correlation_residual_vs_human_mean": pearson(human, resid),
        "human_mean_bins": bin_human(rows, [0, 1, 2, 3, 4, 5]),
        "scores": {
            "judge": {"RPS": float(rps(P, Q).mean()), "CE": float(ce(P, Q).mean()), "TVD": float(tvd(P, Q).mean())},
            "after_shared_level_correction": {
                "RPS": float(rps(P, Qt).mean()),
                "CE": float(ce(P, Qt).mean()),
                "TVD": float(tvd(P, Qt).mean()),
                "mean_judge": float((Qt @ SCORES).mean()),
            },
            "after_per_artifact_mean_match": {
                "RPS": float(rps(P, Qo).mean()),
                "CE": float(ce(P, Qo).mean()),
                "TVD": float(tvd(P, Qo).mean()),
                "mean_judge": float((Qo @ SCORES).mean()),
            },
            "rps_floor": float(rps(P, P).mean()),
        },
        "feature_correlation_with_residual": {name: pearson([r[name] for r in rows], resid) for name in FEATURES},
    }


def task_table(rows):
    by = {}
    for row in rows:
        by.setdefault(row["task"], []).append(row)
    table = []
    for task, group in by.items():
        resid = np.array([r["residual"] for r in group])
        table.append({
            "task": task,
            "n_artifacts": len(group),
            "mean_human": float(np.mean([r["human_mean"] for r in group])),
            "mean_judge": float(np.mean([r["judge_mean"] for r in group])),
            "mean_residual": float(resid.mean()),
        })
    table.sort(key=lambda r: -r["mean_residual"])
    return table


def main():
    rows = load_rows()
    old = [r for r in rows if r["set"] == "old"]
    new = [r for r in rows if r["set"] == "new"]
    if len(old) != 75 or len(new) != 100:
        raise RuntimeError((len(old), len(new)))
    published_bias = float(np.mean([r["residual"] for r in old]))
    if abs(published_bias - 0.18647803123275253) > 1e-9:
        raise RuntimeError(published_bias)
    payload = {
        "candidate": "candidate-fsc-v1",
        "source": str(PRED.relative_to(EXP29.parents[1])),
        "question": "Where does the old-cohort +0.186 level bias of the 50-task candidate come from?",
        "old": cohort_block(old),
        "new": cohort_block(new),
        "old_tasks_highest_residual": task_table(old)[:8],
        "old_tasks_lowest_residual": list(reversed(task_table(old)[-5:])),
    }
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "old_cohort_bias_11-29-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    old_bias = payload["old"]["bias"]
    print("old bias", old_bias)
    print("mse fraction", payload["old"]["fraction_of_mse_that_is_bias_squared"])
    print("corr human", payload["old"]["correlation_residual_vs_human_mean"])
    print("scores", json.dumps(payload["old"]["scores"], indent=2))
    print("bins", json.dumps(payload["old"]["human_mean_bins"], indent=2))
    print("features", json.dumps(payload["old"]["feature_correlation_with_residual"], indent=2))
    print("below3", payload["old"]["mean_residual_human_below_3"], "n", payload["old"]["n_human_below_3"])
    print("atleast3", payload["old"]["mean_residual_human_at_least_3"], "n", payload["old"]["n_human_at_least_3"])
    print("positive", payload["old"]["n_positive_residual"])
    print("top tasks")
    for row in payload["old_tasks_highest_residual"][:5]:
        print(row)


if __name__ == "__main__":
    main()
