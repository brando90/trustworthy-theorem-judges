#!/usr/bin/env python3
"""Freeze the experiment 29 H3-free nested head as candidate-fsc-v1.

Refits only the five specs already written in results/nested_oof_11-27-2026.json.
Does not re-open the selection menu and does not overwrite that receipt.
Writes parameters, per-artifact forecasts, and a reload check under candidate_judge_v1/.
"""
from __future__ import annotations

import csv
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lib29 import (  # noqa: E402
    NESTED_ORDINAL_FEATURES,
    ce,
    fit_config,
    rps,
    smooth,
    tvd,
)
from run_experiment import (  # noqa: E402
    DRAWS,
    SEED,
    constant_forecasts,
    load_artifacts,
    pack_metrics,
    paired_against_constant,
)

EXP = Path(__file__).resolve().parents[1]
NESTED_PATH = EXP / "results/nested_oof_11-27-2026.json"
OUT = EXP / "candidate_judge_v1"
VERSION = "candidate-fsc-v1"
FEATURES = list(NESTED_ORDINAL_FEATURES["h2_h4_struct"])


def spec_from_choice(choice: dict) -> dict:
    if choice["feature_set"] != "h2_h4_struct" or choice["family"] != "ordinal":
        raise RuntimeError(f"unexpected recorded choice: {choice}")
    return {
        "family": "ordinal",
        "feature_set": "h2_h4_struct",
        "features": FEATURES,
        "sources": [],
        "objective": choice["objective"],
        "alpha": float(choice["alpha"]),
        "mix": float(choice["mix"]),
        "const_mode": "pooled",
        "set_aware": False,
        "temperature": float(choice["temperature"]),
    }


def pack_model(model, spec: dict) -> dict:
    th, w = model._unpack(model.v)
    const = model.const
    return {
        "family": "ordinal",
        "features": list(model.cols),
        "objective": model.objective,
        "alpha": model.alpha,
        "mix": model.m,
        "const_mode": model.const_mode,
        "temperature": spec["temperature"],
        "v": [float(x) for x in model.v],
        "thresholds": [float(x) for x in th],
        "weights": {name: float(value) for name, value in zip(model.cols, w)},
        "mu": {name: float(value) for name, value in zip(model.cols, model.mu)},
        "sd": {name: float(value) for name, value in zip(model.cols, model.sd)},
        "const": [float(x) for x in const],
        "optimizer_success": bool(model.optimizer_success),
        "train_loss": float(model.train_loss),
        "weight_norm": float(np.linalg.norm(w)),
    }


def predict_from_pack(D, idx, packed: dict) -> np.ndarray:
    """Replay Ordinal.predict from saved parameters. No optimizer."""
    idx = np.asarray(idx, dtype=int)
    cols = packed["features"]
    X = np.column_stack([np.asarray(D[c], dtype=float)[idx] for c in cols])
    mu = np.array([packed["mu"][c] for c in cols])
    sd = np.array([packed["sd"][c] for c in cols])
    w = np.array([packed["weights"][c] for c in cols])
    th = np.array(packed["thresholds"])
    Xs = (X - mu) / sd
    z = (th[None, :] - (Xs @ w)[:, None]) / float(packed["temperature"])
    F = 1.0 / (1.0 + np.exp(-np.clip(z, -40.0, 40.0)))
    F = np.concatenate([np.zeros((len(idx), 1)), F, np.ones((len(idx), 1))], axis=1)
    Q = np.diff(F, axis=1)
    const = np.array(packed["const"])
    Q = (1.0 - packed["mix"]) * Q + packed["mix"] * const
    return smooth(Q)


def max_abs_diff(a, b, path=""):
    worst = 0.0
    where = path
    if isinstance(a, dict):
        for k in a:
            if k not in b:
                continue
            d, w = max_abs_diff(a[k], b[k], path + "." + k)
            if d > worst:
                worst, where = d, w
        return worst, where
    if isinstance(a, list):
        if a and isinstance(a[0], (int, float)):
            diff = float(np.max(np.abs(np.asarray(a, dtype=float) - np.asarray(b, dtype=float))))
            return diff, path
        for i, (x, y) in enumerate(zip(a, b)):
            d, w = max_abs_diff(x, y, f"{path}[{i}]")
            if d > worst:
                worst, where = d, w
        return worst, where
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return abs(float(a) - float(b)), path
    return 0.0, path


def main():
    published = json.loads(NESTED_PATH.read_text())
    D = load_artifacts("all")
    folds = sorted(set(D["cv5_fold"].tolist()))
    if folds != [0, 1, 2, 3, 4]:
        raise RuntimeError(folds)
    by_fold = {int(row["fold"]): row for row in published["chosen_per_fold"]}
    Q = np.zeros((D["n"], 6))
    Qconst = np.zeros_like(Q)
    packed_folds = []
    for fold in folds:
        te = np.where(D["cv5_fold"] == fold)[0]
        fit_idx = np.where(D["cv5_fold"] != fold)[0]
        spec = spec_from_choice(by_fold[fold])
        model = fit_config(D, fit_idx, spec)
        Q[te] = model.predict(D, te, spec["temperature"])
        Qconst[te] = constant_forecasts(D, fit_idx, te)["constant_set"]
        packed = pack_model(model, spec)
        packed["fold"] = fold
        packed["n_fit"] = int(len(fit_idx))
        packed["n_test"] = int(len(te))
        packed["recorded_inner_rps"] = by_fold[fold]["inner_rps"]
        reloaded = predict_from_pack(D, te, packed)
        if not np.allclose(reloaded, Q[te], atol=1e-12):
            raise RuntimeError(f"reload mismatch on fold {fold}")
        packed_folds.append(packed)
        print(
            f"fold {fold} {spec['objective']} mix={spec['mix']} "
            f"success={model.optimizer_success} weight_norm={packed['weight_norm']:.4f}",
            flush=True,
        )

    P, tasks, sets = D["P"], D["task"], D["set"]
    report = {
        "version": VERSION,
        "source_receipt": "results/nested_oof_11-27-2026.json",
        "numpy": np.__version__,
        "description": (
            "Out-of-fold forecasts from the five specs recorded on 11-27-2026. "
            "Each fold is fit on the other 40 tasks and scored on its 10 tasks. "
            "This file does not refit on all 50 tasks."
        ),
        "features": FEATURES,
        "folds": [
            {
                "fold": p["fold"],
                "objective": p["objective"],
                "alpha": p["alpha"],
                "mix": p["mix"],
                "temperature": p["temperature"],
                "optimizer_success": p["optimizer_success"],
                "weight_norm": p["weight_norm"],
                "train_loss": p["train_loss"],
            }
            for p in packed_folds
        ],
        "models": {
            "nested_primary": pack_metrics(P, Q, tasks, sets),
            "constant_set": pack_metrics(P, Qconst, tasks, sets),
        },
    }
    report["models"]["nested_primary"]["paired_vs_constant_set"] = paired_against_constant(
        P, Q, Qconst, tasks, sets
    )
    worst, where = max_abs_diff(published["models"], report["models"])
    report["match_to_published"] = {
        "max_abs_diff": worst,
        "where": where,
        "draws": DRAWS,
        "seed": SEED,
        "matched": bool(worst < 1e-9),
    }
    print("MATCH", report["match_to_published"], flush=True)
    if not report["match_to_published"]["matched"]:
        raise SystemExit("refit does not reproduce the published nested receipt")

    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "parameters.json").write_text(json.dumps({"version": VERSION, "folds": packed_folds}, indent=2) + "\n")
    (OUT / "metrics.json").write_text(json.dumps(report, indent=2) + "\n")

    scores = np.arange(6)
    human_mean = P @ scores
    judge_mean = Q @ scores
    rows = []
    for i in range(D["n"]):
        row = {
            "item": D["item"][i],
            "task": D["task"][i],
            "set": D["set"][i],
            "split": D["split"][i],
            "cv5_fold": int(D["cv5_fold"][i]),
            "human_mean": float(human_mean[i]),
            "judge_mean": float(judge_mean[i]),
            "residual_judge_minus_human": float(judge_mean[i] - human_mean[i]),
            "rps": float(rps(P[i:i+1], Q[i:i+1])[0]),
            "ce": float(ce(P[i:i+1], Q[i:i+1])[0]),
            "tvd": float(tvd(P[i:i+1], Q[i:i+1])[0]),
        }
        for k in range(6):
            row[f"human_p{k}"] = float(P[i, k])
            row[f"judge_p{k}"] = float(Q[i, k])
        rows.append(row)
    with (OUT / "per_artifact_predictions.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

    # Uniform modal spec: the configuration shared by folds 0, 2 and 4.
    modal = {
        "family": "ordinal",
        "feature_set": "h2_h4_struct",
        "features": FEATURES,
        "sources": [],
        "objective": "ce",
        "alpha": 0.0,
        "mix": 0.25,
        "const_mode": "pooled",
        "set_aware": False,
        "temperature": 1.0,
    }
    Qm = np.zeros_like(Q)
    for fold in folds:
        te = np.where(D["cv5_fold"] == fold)[0]
        fit_idx = np.where(D["cv5_fold"] != fold)[0]
        model = fit_config(D, fit_idx, modal)
        Qm[te] = model.predict(D, te, 1.0)
    modal_report = {
        "spec": {k: modal[k] for k in ("feature_set", "objective", "alpha", "mix", "temperature", "const_mode")},
        "note": "Same spec in every fold. Not the published nested head: fold 1 used RPS and mix 0, fold 3 used CE and mix 0.",
        "models": {"uniform_modal": pack_metrics(P, Qm, tasks, sets)},
    }
    modal_report["models"]["uniform_modal"]["paired_vs_constant_set"] = paired_against_constant(
        P, Qm, Qconst, tasks, sets
    )
    (OUT / "uniform_modal_sensitivity.json").write_text(json.dumps(modal_report, indent=2) + "\n")
    pooled = modal_report["models"]["uniform_modal"]["paired_vs_constant_set"]["pooled"]["dRPS"]
    print("MODAL dRPS", pooled, flush=True)
    manifest = {
        "version": VERSION,
        "role": "designated candidate judge for formal specification coverage on this 175-artifact panel",
        "what_it_is": (
            "Five out-of-fold cumulative-logit fits. Features are the H2 Astra mean, the H2 Opus mean, "
            "three H4 expected scores, and four structural counts. H3 is excluded. "
            "Four folds minimize cross-entropy and one minimizes ranked probability score. "
            "Temperature is 1. The L2 penalty is 0."
        ),
        "what_it_is_not": (
            "Not a single weight vector fit on all 50 tasks. Not a sealed-test judge. "
            "Not a prover of theorem equivalence. Beating the set-aware constant on this already-opened panel "
            "is the minimum proper-score bar for this candidate, not a claim that the judge is optimal."
        ),
        "published_receipt": "results/nested_oof_11-27-2026.json",
        "parameters": "candidate_judge_v1/parameters.json",
        "per_artifact_predictions": "candidate_judge_v1/per_artifact_predictions.csv",
        "metrics": "candidate_judge_v1/metrics.json",
        "uniform_modal_sensitivity": "candidate_judge_v1/uniform_modal_sensitivity.json",
        "match_to_published_max_abs_diff": worst,
        "numpy": np.__version__,
        "scipy_note": "Fit with SciPy L-BFGS-B, maxiter 250, ftol 1e-12, the same call as scripts/lib29.py.",
    }
    (OUT / "CANDIDATE.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("wrote", OUT)


if __name__ == "__main__":
    main()
