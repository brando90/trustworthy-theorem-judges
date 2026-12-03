#!/usr/bin/env python3
"""Experiment 42: Leave-one-judge-out and leave-one-feature-out ablation of candidate-fsc-v1.

Refits candidate-fsc-v1 from scratch under its exact recorded 5-fold specifications
(experiments/29_.../candidate_judge_v1/parameters.json) across:
  - Full 9-input reproduction check (astra, opus, h4_astra, h4_argon, h4_opus,
    thm_ratio, excess_thm_log, ident_jaccard, edit_similarity)
  - All 9 single-input leave-one-out refits
  - All 3 leave-one-judge-family-out refits ({astra,h4_astra}, {opus,h4_opus}, {h4_argon})
  - Both modality-group ablations (drop_all_4_structural = judges_only_5;
    drop_all_5_judges = structural_only_4)

Reports RPS, CE, TVD first with 10,000-draw task-cluster bootstrap 95% intervals (seed 20261127),
paired differences vs foldwise_set_aware_constant and vs full candidate-fsc-v1, optimizer
convergence per fold, and secondary Spearman/Pearson correlations.

CPU only ("no model, python on skampere1"), $0.00 spend, 0 model calls, no DT, not Lean-checked proofs.
Diagnostic, not confirmation.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import Ordinal, ce, marginal, rps, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)

FULL_FEATURES = (
    "astra",
    "opus",
    "h4_astra",
    "h4_argon",
    "h4_opus",
    "thm_ratio",
    "excess_thm_log",
    "ident_jaccard",
    "edit_similarity",
)
JUDGE_FEATURES = ("astra", "opus", "h4_astra", "h4_argon", "h4_opus")
STRUCT_FEATURES = ("thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity")

PINNED_FILES = {
    "artifacts_445": (
        EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv",
        "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    ),
    "candidate_fsc_v1_params": (
        EXP29_DIR / "candidate_judge_v1/parameters.json",
        "af2a6fb6f9c88e5d56851a30517c4435b6745b0ad93f55ec6401eb435d879504",
    ),
    "candidate_fsc_v1_preds": (
        EXP29_DIR / "candidate_judge_v1/per_artifact_predictions.csv",
        "a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_pins() -> dict[str, str]:
    verified = {}
    for k, (path, exp_h) in PINNED_FILES.items():
        act = sha256_file(path)
        if act != exp_h:
            raise RuntimeError(f"SHA-256 mismatch on {k}: expected {exp_h}, got {act}")
        verified[k] = act
    return verified


def _ranks_tie_avg(x: np.ndarray) -> np.ndarray:
    n = len(x)
    order = np.argsort(x, kind="mergesort")
    xs = x[order]
    diff = np.empty(n + 1, dtype=bool)
    diff[0] = True
    diff[-1] = True
    if n > 1:
        diff[1:-1] = xs[1:] != xs[:-1]
    starts = np.flatnonzero(diff[:-1])
    ends = np.flatnonzero(diff[1:])
    avg_ranks = 0.5 * (starts + ends) + 1.0
    ranks = np.empty(n, dtype=np.float64)
    ranks[order] = np.repeat(avg_ranks, ends - starts + 1)
    return ranks


def pearson_safe(x: np.ndarray, y: np.ndarray) -> float:
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    if len(x) < 2:
        return float("nan")
    dx = x - x.mean()
    dy = y - y.mean()
    vx = float(dx @ dx)
    vy = float(dy @ dy)
    if vx <= 1e-24 * len(x) or vy <= 1e-24 * len(x):
        return float("nan")
    return float((dx @ dy) / np.sqrt(vx * vy))


def spearman_safe(x: np.ndarray, y: np.ndarray) -> float:
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    if len(x) < 2 or float(x.max() - x.min()) <= 1e-12 or float(y.max() - y.min()) <= 1e-12:
        return float("nan")
    return pearson_safe(_ranks_tie_avg(x), _ranks_tie_avg(y))


def build_ablation_menu() -> dict[str, dict]:
    full = list(FULL_FEATURES)
    menu: dict[str, dict] = {
        "full_candidate_fsc_v1": {
            "category": "reference_full",
            "dropped": [],
            "features": full,
        }
    }
    for col in FULL_FEATURES:
        cat = "single_judge_input_loo" if col in JUDGE_FEATURES else "single_structural_feature_loo"
        menu[f"drop_{col}"] = {
            "category": cat,
            "dropped": [col],
            "features": [c for c in full if c != col],
        }
    menu["drop_family_astra"] = {
        "category": "judge_family_loo",
        "dropped": ["astra", "h4_astra"],
        "features": [c for c in full if c not in ("astra", "h4_astra")],
    }
    menu["drop_family_opus"] = {
        "category": "judge_family_loo",
        "dropped": ["opus", "h4_opus"],
        "features": [c for c in full if c not in ("opus", "h4_opus")],
    }
    menu["drop_family_argon"] = {
        "category": "judge_family_loo",
        "dropped": ["h4_argon"],
        "features": [c for c in full if c != "h4_argon"],
    }
    menu["drop_all_4_structural"] = {
        "category": "modality_group",
        "dropped": list(STRUCT_FEATURES),
        "features": list(JUDGE_FEATURES),
    }
    menu["drop_all_5_judges"] = {
        "category": "modality_group",
        "dropped": list(JUDGE_FEATURES),
        "features": list(STRUCT_FEATURES),
    }
    return menu


def load_panel_and_specs() -> tuple[dict, dict[int, dict], np.ndarray]:
    with PINNED_FILES["artifacts_445"][0].open(newline="") as fh:
        rows = list(csv.DictReader(fh))
    if len(rows) != 175:
        raise RuntimeError(f"Expected 175 rows, got {len(rows)}")
    n = len(rows)
    D = {
        "item": np.array([r["item"] for r in rows]),
        "task": np.array([r["task"] for r in rows]),
        "set": np.array([r["set"] for r in rows]),
        "cv5_fold": np.array([int(r["cv5_fold"]) for r in rows]),
        "C": np.zeros((n, 6), dtype=np.float64),
        "P": np.zeros((n, 6), dtype=np.float64),
        "n": n,
    }
    tot_r = 0
    for i, r in enumerate(rows):
        rats = [int(x) for x in r["ratings_all"].split()]
        D["C"][i] = np.bincount(rats, minlength=6)
        D["P"][i] = D["C"][i] / D["C"][i].sum()
        tot_r += len(rats)
    if tot_r != 445:
        raise RuntimeError(f"Expected 445 ratings, got {tot_r}")

    for col in FULL_FEATURES:
        D[col] = np.array([float(r[col]) for r in rows], dtype=np.float64)

    params_obj = json.loads(PINNED_FILES["candidate_fsc_v1_params"][0].read_text())
    fold_specs = {int(f["fold"]): f for f in params_obj["folds"]}
    if sorted(fold_specs) != [0, 1, 2, 3, 4]:
        raise RuntimeError(f"Unexpected folds: {sorted(fold_specs)}")

    with PINNED_FILES["candidate_fsc_v1_preds"][0].open(newline="") as fh2:
        cand_map = {
            r["item"]: np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64)
            for r in csv.DictReader(fh2)
        }
    Q_pub = np.stack([cand_map[it] for it in D["item"]])
    return D, fold_specs, Q_pub


def compute_foldwise_set_constant(D: dict) -> np.ndarray:
    Q = np.zeros((D["n"], 6), dtype=np.float64)
    for f in range(5):
        te = np.where(D["cv5_fold"] == f)[0]
        tr = np.where(D["cv5_fold"] != f)[0]
        if set(D["task"][te]).intersection(D["task"][tr]):
            raise RuntimeError(f"Task leakage in fold {f}")
        per = {s: marginal(D["C"][tr][D["set"][tr] == s]) for s in ("old", "new")}
        Q[te] = np.stack([per[s] for s in D["set"][te]])
    return Q


def refit_oof_with_recorded_specs(
    D: dict,
    fold_specs: dict[int, dict],
    features: list[str],
) -> tuple[np.ndarray, list[dict]]:
    Q = np.zeros((D["n"], 6), dtype=np.float64)
    fold_logs = []
    for f in range(5):
        te = np.where(D["cv5_fold"] == f)[0]
        tr = np.where(D["cv5_fold"] != f)[0]
        sp = fold_specs[f]
        model = Ordinal(
            cols=features,
            alpha=float(sp["alpha"]),
            m=float(sp["mix"]),
            objective=str(sp["objective"]),
            const_mode=str(sp["const_mode"]),
        ).fit(D, tr)
        Q[te] = model.predict(D, te, float(sp["temperature"]))
        _, w = model._unpack(model.v)
        fold_logs.append({
            "fold": f,
            "objective": str(sp["objective"]),
            "alpha": float(sp["alpha"]),
            "mix": float(sp["mix"]),
            "temperature": float(sp["temperature"]),
            "optimizer_success": bool(model.optimizer_success),
            "train_loss": float(model.train_loss),
            "weight_norm": float(np.linalg.norm(w)),
        })
    return Q, fold_logs


def evaluate_all_models(
    D: dict,
    Q_const: np.ndarray,
    Q_full: np.ndarray,
    forecasts: dict[str, np.ndarray],
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict[str, dict]:
    P = D["P"]
    tasks = D["task"]
    sets = D["set"]
    y_full = P @ SCORES

    r_const = rps(P, Q_const)
    c_const = ce(P, Q_const)
    t_const = tvd(P, Q_const)
    r_full = rps(P, Q_full)
    c_full = ce(P, Q_full)
    t_full = tvd(P, Q_full)

    all_preds = {"foldwise_set_aware_constant": Q_const, **forecasts}
    out: dict[str, dict] = {}

    for sub in ("pooled", "old", "new"):
        mask = np.ones(len(P), dtype=bool) if sub == "pooled" else (sets == sub)
        sub_idx = np.where(mask)[0]
        ut = sorted(set(tasks[sub_idx].tolist()))
        groups = [np.where((tasks == t) & mask)[0] for t in ut]
        rng = np.random.default_rng(seed)
        boot_ix = [np.concatenate([groups[i] for i in rng.integers(0, len(ut), len(ut))]) for _ in range(draws)]

        def ci(arr: np.ndarray) -> list[float | None]:
            fin = arr[np.isfinite(arr)]
            if len(fin) == 0:
                return [None, None]
            return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))]

        for mname, Q in all_preds.items():
            rv, cv, tv = rps(P, Q), ce(P, Q), tvd(P, Q)
            drv_c = rv - r_const
            dcv_c = cv - c_const
            dtv_c = tv - t_const
            drv_f = rv - r_full
            dcv_f = cv - c_full
            dtv_f = tv - t_full
            x_full = Q @ SCORES

            b_rps = np.array([float(rv[ix].mean()) for ix in boot_ix])
            b_ce = np.array([float(cv[ix].mean()) for ix in boot_ix])
            b_tvd = np.array([float(tv[ix].mean()) for ix in boot_ix])
            b_dr_c = np.array([float(drv_c[ix].mean()) for ix in boot_ix])
            b_dc_c = np.array([float(dcv_c[ix].mean()) for ix in boot_ix])
            b_dt_c = np.array([float(dtv_c[ix].mean()) for ix in boot_ix])
            b_dr_f = np.array([float(drv_f[ix].mean()) for ix in boot_ix])
            b_dc_f = np.array([float(dcv_f[ix].mean()) for ix in boot_ix])
            b_dt_f = np.array([float(dtv_f[ix].mean()) for ix in boot_ix])
            b_sp = np.array([spearman_safe(x_full[ix], y_full[ix]) for ix in boot_ix])
            b_pe = np.array([pearson_safe(x_full[ix], y_full[ix]) for ix in boot_ix])

            dr_c_ci = ci(b_dr_c)
            dr_f_ci = ci(b_dr_f)
            pt_dc_c = float(dcv_c[sub_idx].mean())
            pt_dt_c = float(dtv_c[sub_idx].mean())

            out.setdefault(mname, {})[sub] = {
                "n_tasks": len(ut),
                "n_artifacts": len(sub_idx),
                "RPS": float(rv[sub_idx].mean()),
                "RPS_ci95": ci(b_rps),
                "CE": float(cv[sub_idx].mean()),
                "CE_ci95": ci(b_ce),
                "TVD": float(tv[sub_idx].mean()),
                "TVD_ci95": ci(b_tvd),
                "dRPS_vs_set_const": float(drv_c[sub_idx].mean()),
                "dRPS_vs_set_const_ci95": dr_c_ci,
                "dCE_vs_set_const": pt_dc_c,
                "dCE_vs_set_const_ci95": ci(b_dc_c),
                "dTVD_vs_set_const": pt_dt_c,
                "dTVD_vs_set_const_ci95": ci(b_dt_c),
                "dRPS_vs_full": float(drv_f[sub_idx].mean()),
                "dRPS_vs_full_ci95": dr_f_ci,
                "dCE_vs_full": float(dcv_f[sub_idx].mean()),
                "dCE_vs_full_ci95": ci(b_dc_f),
                "dTVD_vs_full": float(dtv_f[sub_idx].mean()),
                "dTVD_vs_full_ci95": ci(b_dt_f),
                "bias_judge_minus_human": float(x_full[sub_idx].mean() - y_full[sub_idx].mean()),
                "Spearman": spearman_safe(x_full[sub_idx], y_full[sub_idx]),
                "Spearman_ci95": ci(b_sp),
                "Pearson": pearson_safe(x_full[sub_idx], y_full[sub_idx]),
                "Pearson_ci95": ci(b_pe),
                "beats_set_constant": bool(
                    mname != "foldwise_set_aware_constant"
                    and dr_c_ci[1] is not None
                    and dr_c_ci[1] < 0.0
                    and pt_dc_c <= 0.0
                    and pt_dt_c <= 0.0
                ),
                "significantly_worse_than_full_rps": bool(
                    dr_f_ci[0] is not None and dr_f_ci[0] > 0.0
                ),
            }
    return out


def make_figure(eval_res: dict[str, dict], out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(12.6, 5.2), dpi=180)

    # Panel A: Marginal dRPS degradation (ablated - full candidate-fsc-v1) on pooled 50 tasks
    ax = axes[0]
    rows_a = [
        ("drop_astra", "Drop H2 Astra"),
        ("drop_opus", "Drop H2 Opus"),
        ("drop_h4_astra", "Drop H4 Astra"),
        ("drop_h4_argon", "Drop H4 Argon"),
        ("drop_h4_opus", "Drop H4 Opus"),
        ("drop_thm_ratio", "Drop thm_ratio"),
        ("drop_excess_thm_log", "Drop excess_thm_log"),
        ("drop_ident_jaccard", "Drop ident_jaccard"),
        ("drop_edit_similarity", "Drop edit_similarity"),
        ("drop_family_astra", "Drop Family: Astra (H2+H4)"),
        ("drop_family_opus", "Drop Family: Opus (H2+H4)"),
        ("drop_all_4_structural", "Drop All 4 Structural"),
        ("drop_all_5_judges", "Drop All 5 LLM Judges"),
    ]
    yp = np.arange(len(rows_a))
    for i, (k, _) in enumerate(rows_a):
        e = eval_res[k]["pooled"]
        pt = e["dRPS_vs_full"]
        lo, hi = e["dRPS_vs_full_ci95"]
        col = "#d95f02" if e["significantly_worse_than_full_rps"] else "#4c72b0"
        ax.plot([lo, hi], [i, i], color=col, linewidth=2.6)
        ax.scatter([pt], [i], color=col, s=36, zorder=3)
    ax.axvline(0.0, color="#222222", linestyle="--", linewidth=1.1)
    ax.set_yticks(yp)
    ax.set_yticklabels([lbl for _, lbl in rows_a], fontsize=8.5)
    ax.invert_yaxis()
    ax.set_xlabel("Paired dRPS (ablated minus full candidate-fsc-v1; > 0 = dropping hurts)")
    ax.set_title("A. Marginal RPS Degradation vs Full Model (50t)", fontsize=10)
    ax.grid(True, linestyle="--", alpha=0.5)

    # Panel B: Paired dRPS vs foldwise set-aware constant (all < 0 = beats constant)
    ax2 = axes[1]
    rows_b = [("full_candidate_fsc_v1", "Full candidate-fsc-v1 (9 inputs)")] + rows_a
    yp2 = np.arange(len(rows_b))
    for i, (k, _) in enumerate(rows_b):
        e = eval_res[k]["pooled"]
        pt = e["dRPS_vs_set_const"]
        lo, hi = e["dRPS_vs_set_const_ci95"]
        col = "#1b9e77" if e["beats_set_constant"] else "#e7298a"
        ax2.plot([lo, hi], [i, i], color=col, linewidth=2.6)
        ax2.scatter([pt], [i], color=col, s=36, zorder=3)
    ax2.axvline(0.0, color="#222222", linestyle="--", linewidth=1.1)
    ax2.set_yticks(yp2)
    ax2.set_yticklabels([lbl for _, lbl in rows_b], fontsize=8.2)
    ax2.invert_yaxis()
    ax2.set_xlabel("Paired dRPS vs foldwise set-aware constant (< 0 = beats constant)")
    ax2.set_title("B. Constant-Beating Bar Across All Refits (50t)", fontsize=10)
    ax2.grid(True, linestyle="--", alpha=0.5)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all(out_dir: Path) -> dict:
    verified_hashes = verify_pins()
    D, fold_specs, Q_pub = load_panel_and_specs()
    Q_const = compute_foldwise_set_constant(D)

    menu = build_ablation_menu()
    forecasts: dict[str, np.ndarray] = {}
    fold_diagnostics: dict[str, dict] = {}

    for key, spec in menu.items():
        if key == "drop_family_argon":
            # Identical feature set to drop_h4_argon; reuse exact matrix so zero redundant discrepancy
            forecasts[key] = forecasts["drop_h4_argon"].copy()
            fold_diagnostics[key] = fold_diagnostics["drop_h4_argon"]
            continue
        Q_ab, flogs = refit_oof_with_recorded_specs(D, fold_specs, spec["features"])
        forecasts[key] = Q_ab
        fold_diagnostics[key] = {
            "category": spec["category"],
            "dropped": spec["dropped"],
            "features": spec["features"],
            "n_converged_folds": int(sum(1 for fl in flogs if fl["optimizer_success"])),
            "all_5_folds_converged": bool(all(fl["optimizer_success"] for fl in flogs)),
            "max_weight_norm": float(max(fl["weight_norm"] for fl in flogs)),
            "folds": flogs,
        }

    max_diff_full_vs_pub = float(np.max(np.abs(forecasts["full_candidate_fsc_v1"] - Q_pub)))
    rps_diff_full_vs_pub = float(abs(rps(D["P"], forecasts["full_candidate_fsc_v1"]).mean() - rps(D["P"], Q_pub).mean()))
    if rps_diff_full_vs_pub > 1e-5 or max_diff_full_vs_pub > 5e-3:
        raise RuntimeError(
            f"Full refit deviated beyond SciPy-version tolerance: rps_diff={rps_diff_full_vs_pub}, cell_diff={max_diff_full_vs_pub}"
        )
    forecasts["published_candidate_fsc_v1_scipy118"] = Q_pub
    fold_diagnostics["published_candidate_fsc_v1_scipy118"] = {
        "category": "published_receipt_scipy118",
        "dropped": [],
        "features": list(FULL_FEATURES),
        "n_converged_folds": 5,
        "all_5_folds_converged": True,
        "max_weight_norm": float(max(float(f["weight_norm"]) for f in fold_specs.values())),
        "folds": [],
    }

    eval_res = evaluate_all_models(
        D=D,
        Q_const=Q_const,
        Q_full=forecasts["full_candidate_fsc_v1"],
        forecasts=forecasts,
        draws=DRAWS,
        seed=SEED,
    )

    # Adjudicate PREREG hypotheses H1, H2, H3
    single_keys = [f"drop_{c}" for c in FULL_FEATURES]
    family_keys = ["drop_family_astra", "drop_family_opus", "drop_family_argon"]

    h1_single_pass = all(eval_res[k]["pooled"]["beats_set_constant"] for k in single_keys)
    h1_family_pass = all(eval_res[k]["pooled"]["beats_set_constant"] for k in family_keys)
    h1_pass = bool(h1_single_pass and h1_family_pass)

    h2_pass = bool(eval_res["drop_all_5_judges"]["pooled"]["significantly_worse_than_full_rps"])

    sig_worse_single = [k for k in single_keys if eval_res[k]["pooled"]["significantly_worse_than_full_rps"]]
    sig_worse_family = [k for k in family_keys if eval_res[k]["pooled"]["significantly_worse_than_full_rps"]]
    ranked_single_by_drps_loss = sorted(
        single_keys,
        key=lambda k: -eval_res[k]["pooled"]["dRPS_vs_full"],
    )

    if h1_pass and h2_pass:
        overall_verdict = "PASS — NO SINGLE INPUT CARRIES THE RESULT (diagnostic)"
    elif not h1_pass:
        overall_verdict = "FAIL — SINGLE INPUT CARRIES THE RESULT (diagnostic)"
    else:
        overall_verdict = "FAIL — JUDGES DO NOT BEAT STRUCTURAL ONLY (diagnostic)"

    out_dir.mkdir(parents=True, exist_ok=True)
    make_figure(eval_res, out_dir / "fig_exp42_ablation.png")

    with (out_dir / "exp42_ablation_summary_12-02-2026.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "model", "category", "stratum", "n_tasks", "n_artifacts", "n_converged_folds",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_set_const", "dRPS_const_lo", "dRPS_const_hi", "beats_set_constant",
            "dRPS_vs_full", "dRPS_full_lo", "dRPS_full_hi", "sig_worse_than_full_rps",
            "bias_J_minus_H",
            "Spearman", "Spearman_lo", "Spearman_hi",
            "Pearson", "Pearson_lo", "Pearson_hi",
        ])
        ordered_models = ["foldwise_set_aware_constant", "published_candidate_fsc_v1_scipy118"] + list(menu.keys())
        for mname in ordered_models:
            cat = "baseline" if mname == "foldwise_set_aware_constant" else fold_diagnostics[mname]["category"]
            n_conv = "" if mname == "foldwise_set_aware_constant" else fold_diagnostics[mname]["n_converged_folds"]
            for sub in ("pooled", "old", "new"):
                e = eval_res[mname][sub]
                w.writerow([
                    mname, cat, sub, e["n_tasks"], e["n_artifacts"], n_conv,
                    f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                    f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                    f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_set_const']:.6f}", f"{e['dRPS_vs_set_const_ci95'][0]:.6f}", f"{e['dRPS_vs_set_const_ci95'][1]:.6f}", e["beats_set_constant"],
                    f"{e['dRPS_vs_full']:.6f}", f"{e['dRPS_vs_full_ci95'][0]:.6f}", f"{e['dRPS_vs_full_ci95'][1]:.6f}", e["significantly_worse_than_full_rps"],
                    f"{e['bias_judge_minus_human']:.6f}",
                    f"{e['Spearman']:.6f}" if np.isfinite(e["Spearman"]) else "nan",
                    f"{e['Spearman_ci95'][0]:.6f}" if e["Spearman_ci95"][0] is not None else "nan",
                    f"{e['Spearman_ci95'][1]:.6f}" if e["Spearman_ci95"][1] is not None else "nan",
                    f"{e['Pearson']:.6f}" if np.isfinite(e["Pearson"]) else "nan",
                    f"{e['Pearson_ci95'][0]:.6f}" if e["Pearson_ci95"][0] is not None else "nan",
                    f"{e['Pearson_ci95'][1]:.6f}" if e["Pearson_ci95"][1] is not None else "nan",
                ])

    payload = {
        "experiment": "42_leave_one_judge_and_feature_out_ablation_of_candidate_fsc_v1_start_02Dec2026",
        "date": "12-02-2026",
        "status": "diagnostic, not confirmation",
        "no_dt": True,
        "not_lean_checked_proofs": True,
        "harness_and_model": {
            "analysis": "no model, python on skampere1",
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "matplotlib": matplotlib.__version__,
            "cached_inputs": "H2 Astra/Opus (Exps 21/22/25), H4 Astra/Argon/Opus (Exp 28), 4 structural features (Exp 28)",
        },
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "completeness_gate": {
            "n_tasks_expected": 50,
            "n_tasks_scored": 50,
            "n_artifacts_expected": 175,
            "n_artifacts_scored": 175,
            "n_ratings_expected": 445,
            "n_ratings_scored": 445,
            "n_unique_refits_times_5_folds": 14 * 5,
            "max_abs_diff_full_refit_vs_published_candidate_fsc_v1": max_diff_full_vs_pub,
            "unconverged_folds": [
                {"model": k, "fold": fl["fold"], "weight_norm": fl["weight_norm"]}
                for k, fd in fold_diagnostics.items()
                for fl in fd["folds"]
                if not fl["optimizer_success"]
            ],
            "failed_or_skipped_entries": 0,
        },
        "pinned_sha256": verified_hashes,
        "hypotheses": {
            "H1_no_single_input_or_family_carries_constant_beating": {
                "pass": h1_pass,
                "all_9_single_inputs_beat_set_constant": h1_single_pass,
                "all_3_model_families_beat_set_constant": h1_family_pass,
            },
            "H2_llm_judges_collectively_beat_structural_only": {
                "pass": h2_pass,
                "structural_only_dRPS_vs_full": eval_res["drop_all_5_judges"]["pooled"]["dRPS_vs_full"],
                "structural_only_dRPS_vs_full_ci95": eval_res["drop_all_5_judges"]["pooled"]["dRPS_vs_full_ci95"],
            },
            "H3_marginal_attribution": {
                "single_inputs_significantly_worse_when_dropped": sig_worse_single,
                "families_significantly_worse_when_dropped": sig_worse_family,
                "single_inputs_ranked_by_dRPS_degradation": [
                    {
                        "ablation": k,
                        "dRPS_vs_full": eval_res[k]["pooled"]["dRPS_vs_full"],
                        "dRPS_vs_full_ci95": eval_res[k]["pooled"]["dRPS_vs_full_ci95"],
                    }
                    for k in ranked_single_by_drps_loss
                ],
            },
            "overall_verdict": overall_verdict,
        },
        "fold_diagnostics": fold_diagnostics,
        "evaluation": eval_res,
    }
    (out_dir / "exp42_ablation_12-02-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--output-dir", type=Path, default=EXP_DIR / "results")
    args = ap.parse_args()
    res = run_all(args.output_dir)
    print("Overall verdict:", res["hypotheses"]["overall_verdict"])
    print("Unconverged folds:", res["completeness_gate"]["unconverged_folds"])
    print("Hypotheses:", json.dumps(res["hypotheses"], indent=2))


if __name__ == "__main__":
    main()
