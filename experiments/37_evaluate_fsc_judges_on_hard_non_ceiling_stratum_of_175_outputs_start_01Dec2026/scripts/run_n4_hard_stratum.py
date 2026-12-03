#!/usr/bin/env python3
"""Experiment 37 (N4): Ceiling-robust evaluation on the hard non-ceiling item stratum.

Uses rating-value-free stratifiers fixed before observing stratum proper scores:
  1. New cohort (100 items, 25 tasks): exact Experiment 30 rank score (Top-25, Middle-50, Bottom-25)
     plus count-free sensitivity (disagreement_std + non_ceiling_uncertainty).
  2. Old cohort (75 items, 25 tasks): H3-free 5-judge uncertainty score tertiles (25 + 25 + 25).
  3. Pooled Hard Stratum (New Top-25 + Old T1 = 50 items) and 20-task test hard subset (F8).

Diagnostic, not confirmation ("no model, python on skampere1"), $0, no DT, not Lean-checked proofs.
"""
from __future__ import annotations

import csv
import hashlib
import json
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

EXP27_DIR = ROOT / "experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026"
EXP28_DIR = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP30_DIR = ROOT / "experiments/30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import F8_FEATURES, Ordinal, ce, marginal, rps, smooth, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)

PINNED_SHA256 = {
    "exp30_priority_all_new": (
        EXP30_DIR / "results/next_ratings_priority_all_new_items_11-27-2026.csv",
        "f63083db07528da54ab7b110a3decbc7ed8ac2aa3abe651142f61d78ae1b4d37",
    ),
    "artifacts_445": (
        EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv",
        "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    ),
    "candidate_fsc_v1": (
        EXP29_DIR / "candidate_judge_v1/per_artifact_predictions.csv",
        "a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8",
    ),
    "phase0_oof_forecasts": (
        EXP34_DIR / "results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv",
        "dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98",
    ),
    "h2_scores_445": (
        EXP28_DIR / "data_11-26-2026/judge_scores_h2_11-26-2026.csv",
        "1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3",
    ),
    "rescore_1130_new": (
        EXP27_DIR / "data_11-30-2026/human_ratings_new_11-24-2026.csv",
        "cf1b57ac83279c517ba0722a89d8b5d4977d50abe46d3adc1d63b35ba3f72ee8",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_pins() -> dict[str, str]:
    verified = {}
    for k, (path, exp_h) in PINNED_SHA256.items():
        act = sha256_file(path)
        if act != exp_h:
            raise RuntimeError(f"SHA-256 mismatch for {k}: expected {exp_h}, got {act}")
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


def icc_a1(y_hat: np.ndarray, y: np.ndarray) -> float:
    x = np.column_stack([np.asarray(y_hat, dtype=np.float64), np.asarray(y, dtype=np.float64)])
    n, k = x.shape
    if n < 2:
        return float("nan")
    grand = x.mean()
    rmean = x.mean(axis=1)
    cmean = x.mean(axis=0)
    msr = k * np.sum((rmean - grand) ** 2) / (n - 1)
    msc = n * np.sum((cmean - grand) ** 2) / (k - 1)
    resid = x - rmean[:, None] - cmean[None, :] + grand
    mse = np.sum(resid ** 2) / ((n - 1) * (k - 1))
    denom_a = msr + (k - 1) * mse + (k / n) * (msc - mse)
    return float((msr - mse) / denom_a) if denom_a > 0 else float("nan")


def compute_h3_free_5judge_score(member_probs_5: list[np.ndarray]) -> float:
    """Compute std_ddof1(expected_scores) + (entropy(mean_prob)/log(6)) * (1 - mean_prob[5]).

    Uses zero human rating values and zero rating counts.
    """
    exps = np.array([float(p @ SCORES) for p in member_probs_5], dtype=np.float64)
    dis = float(np.std(exps, ddof=1))
    mprob = np.mean(np.stack(member_probs_5, axis=0), axis=0)
    mprob = mprob / mprob.sum()
    ent = -float(np.sum(np.where(mprob > 0, mprob * np.log(np.where(mprob > 0, mprob, 1.0)), 0.0))) / math.log(6.0)
    non_ceil = ent * (1.0 - float(mprob[5]))
    return dis + non_ceil


def loto_constant(C: np.ndarray, tasks: np.ndarray) -> np.ndarray:
    Q = np.zeros((len(tasks), 6), dtype=np.float64)
    ut = set(tasks.tolist())
    if len(ut) < 2:
        Q[:] = marginal(C)
        return Q
    for t in ut:
        te = np.where(tasks == t)[0]
        tr = np.where(tasks != t)[0]
        Q[te] = marginal(C[tr])
    return Q


def load_panel() -> dict:
    rows = list(csv.DictReader(PINNED_SHA256["artifacts_445"][0].open(newline="")))
    n = len(rows)
    items = np.array([r["item"] for r in rows])
    tasks = np.array([r["task"] for r in rows])
    sets = np.array([r["set"] for r in rows])
    splits = np.array([r["split"] for r in rows])
    folds = np.array([int(r["cv5_fold"]) for r in rows])
    C = np.zeros((n, 6), dtype=np.float64)
    P = np.zeros((n, 6), dtype=np.float64)
    for i, r in enumerate(rows):
        rats = [int(x) for x in r["ratings_all"].split()]
        C[i] = np.bincount(rats, minlength=6)
        P[i] = C[i] / C[i].sum()

    D = {
        "item": items,
        "task": tasks,
        "set": sets,
        "split": splits,
        "cv5_fold": folds,
        "C": C,
        "P": P,
        "n": n,
    }
    for col in ("astra", "opus", "h3_score", "h3_expected"):
        D[col] = np.array([float(r[col]) for r in rows], dtype=np.float64)

    # Raw H2 histograms + H4 probability vectors for old-cohort H3-free 5-judge stratifier
    h2_by_j: dict[str, dict[str, list[int]]] = {"H2_astra": {}, "H2_opus": {}}
    for r in csv.DictReader(PINNED_SHA256["h2_scores_445"][0].open(newline="")):
        if r["judge"] in h2_by_j:
            h2_by_j[r["judge"]].setdefault(r["item"], []).append(int(r["score_0to5"]))

    old_scores_5j = np.zeros(n, dtype=np.float64)
    for i, r in enumerate(rows):
        it = r["item"]
        p_h2_a = np.bincount(h2_by_j["H2_astra"][it], minlength=6) / 3.0
        p_h2_o = np.bincount(h2_by_j["H2_opus"][it], minlength=6) / 3.0
        p_h4_a = np.array([float(r[f"h4_astra_p{k}"]) for k in range(6)], dtype=np.float64)
        p_h4_g = np.array([float(r[f"h4_argon_p{k}"]) for k in range(6)], dtype=np.float64)
        p_h4_o = np.array([float(r[f"h4_opus_p{k}"]) for k in range(6)], dtype=np.float64)
        old_scores_5j[i] = compute_h3_free_5judge_score([p_h2_a, p_h2_o, p_h4_a, p_h4_g, p_h4_o])
    D["h3_free_5judge_uncertainty"] = old_scores_5j

    # Forecasts on all 175 items
    forecasts: dict[str, np.ndarray] = {}
    by_model: dict[str, dict[str, np.ndarray]] = {}
    for r in csv.DictReader(PINNED_SHA256["phase0_oof_forecasts"][0].open(newline="")):
        by_model.setdefault(r["model"], {})[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)], dtype=np.float64)
    forecasts["foldwise_set_aware_constant"] = np.stack([by_model["constant_set"][it] for it in items])
    for mname in ("FG8_3fam_struct", "FG8_3fam_struct_plus_thm_ratio", "h4_struct"):
        forecasts[mname] = np.stack([by_model[mname][it] for it in items])
    cand_map = {
        r["item"]: np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64)
        for r in csv.DictReader(PINNED_SHA256["candidate_fsc_v1"][0].open(newline=""))
    }
    forecasts["candidate-fsc-v1"] = np.stack([cand_map[it] for it in items])
    for j in ("H2_astra", "H2_opus"):
        forecasts[j] = np.stack([smooth(np.bincount(h2_by_j[j][it], minlength=6) / 3.0) for it in items])
    D["forecasts"] = forecasts

    # Load Exp 30 rank file for the 100 new items
    exp30_rows = list(csv.DictReader(PINNED_SHA256["exp30_priority_all_new"][0].open(newline="")))
    if len(exp30_rows) != 100:
        raise RuntimeError(f"Expected 100 rows in Exp 30 CSV, got {len(exp30_rows)}")
    D["exp30_rows"] = exp30_rows

    # Also load 11-30 254-rating new ratings sensitivity
    r1130 = {
        r["item"]: [int(x) for x in r["ratings_sorted_0to5_rater_identity_removed"].split()]
        for r in csv.DictReader(PINNED_SHA256["rescore_1130_new"][0].open(newline=""))
    }
    C_1130 = C.copy()
    P_1130 = P.copy()
    for i, it in enumerate(items):
        if it in r1130:
            c = np.bincount(r1130[it], minlength=6).astype(np.float64)
            C_1130[i] = c
            P_1130[i] = c / c.sum()
    D["C_1130"] = C_1130
    D["P_1130"] = P_1130
    return D


def evaluate_stratum(
    idx: np.ndarray,
    tasks_all: np.ndarray,
    C_all: np.ndarray,
    P_all: np.ndarray,
    forecasts_all: dict[str, np.ndarray],
    baseline_key: str,
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict:
    tasks = tasks_all[idx]
    C = C_all[idx]
    P = P_all[idx]
    ut = np.array(sorted(set(tasks.tolist())))
    groups = [np.where(tasks == t)[0] for t in ut]
    rng = np.random.default_rng(seed)
    boot_ix = [np.concatenate([groups[i] for i in rng.integers(0, len(ut), len(ut))]) for _ in range(draws)]

    Q_base = forecasts_all[baseline_key][idx]
    Q_oracle_stratum_loto = loto_constant(C, tasks)
    r_base = rps(P, Q_base)
    c_base = ce(P, Q_base)
    t_base = tvd(P, Q_base)
    r_orac = rps(P, Q_oracle_stratum_loto)
    y = P @ SCORES

    def ci_info(arr: np.ndarray) -> tuple[list[float | None], int]:
        fin = arr[np.isfinite(arr)]
        n_nan = int(len(arr) - len(fin))
        if len(fin) == 0:
            return [None, None], n_nan
        return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))], n_nan

    models_in = {**{m: Q[idx] for m, Q in forecasts_all.items()}, "oracle_within_stratum_loto_constant": Q_oracle_stratum_loto}
    out_m = {}
    for mname, Q in models_in.items():
        rv = rps(P, Q)
        cv = ce(P, Q)
        tv = tvd(P, Q)
        drv = rv - r_base
        dcv = cv - c_base
        dtv = tv - t_base
        drv_orac = rv - r_orac
        x = Q @ SCORES

        b_rps = np.array([float(rv[ix].mean()) for ix in boot_ix])
        b_ce = np.array([float(cv[ix].mean()) for ix in boot_ix])
        b_tvd = np.array([float(tv[ix].mean()) for ix in boot_ix])
        b_drps = np.array([float(drv[ix].mean()) for ix in boot_ix])
        b_dce = np.array([float(dcv[ix].mean()) for ix in boot_ix])
        b_dtvd = np.array([float(dtv[ix].mean()) for ix in boot_ix])
        b_drps_orac = np.array([float(drv_orac[ix].mean()) for ix in boot_ix])
        b_sp = np.array([spearman_safe(x[ix], y[ix]) for ix in boot_ix])
        b_pe = np.array([pearson_safe(x[ix], y[ix]) for ix in boot_ix])

        drps_ci, _ = ci_info(b_drps)
        dce_ci, _ = ci_info(b_dce)
        dtvd_ci, _ = ci_info(b_dtvd)
        sp_ci, sp_nan = ci_info(b_sp)
        pe_ci, pe_nan = ci_info(b_pe)
        sp_pt = spearman_safe(x, y)
        pe_pt = pearson_safe(x, y)

        out_m[mname] = {
            "RPS": float(rv.mean()),
            "RPS_ci95": ci_info(b_rps)[0],
            "CE": float(cv.mean()),
            "CE_ci95": ci_info(b_ce)[0],
            "TVD": float(tv.mean()),
            "TVD_ci95": ci_info(b_tvd)[0],
            "dRPS_vs_set_constant": float(drv.mean()),
            "dRPS_ci95": drps_ci,
            "dRPS_p_ge0": float((1 + np.sum(b_drps >= 0.0)) / (draws + 1)),
            "dCE_vs_set_constant": float(dcv.mean()),
            "dCE_ci95": dce_ci,
            "dTVD_vs_set_constant": float(dtv.mean()),
            "dTVD_ci95": dtvd_ci,
            "dRPS_vs_oracle_stratum_loto": float(drv_orac.mean()),
            "dRPS_vs_oracle_stratum_loto_ci95": ci_info(b_drps_orac)[0],
            "bias_judge_minus_human": float(x.mean() - y.mean()),
            "mean_judge": float(x.mean()),
            "mean_human": float(y.mean()),
            "ICC_A1": icc_a1(x, y),
            "Spearman": sp_pt if np.isfinite(sp_pt) else None,
            "Spearman_ci95": sp_ci,
            "Spearman_nan_draws": sp_nan,
            "Pearson": pe_pt if np.isfinite(pe_pt) else None,
            "Pearson_ci95": pe_ci,
            "Pearson_nan_draws": pe_nan,
            "beats_set_constant": bool(
                mname != baseline_key
                and drps_ci[1] is not None
                and drps_ci[1] < 0.0
                and float(dcv.mean()) <= 0.0
                and float(dtv.mean()) <= 0.0
            ),
        }

    total_rats = int(C.sum())
    total_fives = int(C[:, 5].sum())
    return {
        "n_tasks": int(len(ut)),
        "n_artifacts": int(len(idx)),
        "n_ratings": total_rats,
        "n_fives": total_fives,
        "five_rate": float(total_fives / total_rats),
        "human_mean": float(y.mean()),
        "models": out_m,
    }


def make_figure(strata_res: dict, out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(11.4, 4.6), dpi=180)

    # Panel A: New cohort strata RPS (Set Const vs candidate-fsc-v1 vs FG8+thm_ratio vs Oracle Stratum LOTO)
    ax = axes[0]
    s_keys = ["New_Top25_Hard", "New_Mid50", "New_Bottom25_Ceiling"]
    s_lbls = [
        f"New Top-25 Hard\n({strata_res['New_Top25_Hard']['n_fives']}/{strata_res['New_Top25_Hard']['n_ratings']} 5s)",
        f"New Middle-50\n({strata_res['New_Mid50']['n_fives']}/{strata_res['New_Mid50']['n_ratings']} 5s)",
        f"New Bottom-25\n({strata_res['New_Bottom25_Ceiling']['n_fives']}/{strata_res['New_Bottom25_Ceiling']['n_ratings']} 5s)",
    ]
    x = np.arange(len(s_keys))
    w = 0.21
    ax.bar(x - 1.5 * w, [strata_res[k]["models"]["foldwise_set_aware_constant"]["RPS"] for k in s_keys], width=w, color="#8da0cb", label="Set-Aware Const")
    ax.bar(x - 0.5 * w, [strata_res[k]["models"]["oracle_within_stratum_loto_constant"]["RPS"] for k in s_keys], width=w, color="#fc8d62", label="Oracle Stratum Const")
    ax.bar(x + 0.5 * w, [strata_res[k]["models"]["candidate-fsc-v1"]["RPS"] for k in s_keys], width=w, color="#1b9e77", label="candidate-fsc-v1")
    ax.bar(x + 1.5 * w, [strata_res[k]["models"]["FG8_3fam_struct"]["RPS"] for k in s_keys], width=w, color="#7570b3", label="FG8_3fam_struct")
    ax.set_xticks(x)
    ax.set_xticklabels(s_lbls, fontsize=8.5)
    ax.set_ylabel("Normalized RPS (lower is better)")
    ax.set_title("A. New-Cohort Strata Chosen Without Ratings")
    ax.grid(True, linestyle="--", alpha=0.5)
    ax.legend(loc="upper right", fontsize=7.8)

    # Panel B: Paired dRPS (candidate-fsc-v1 minus Set-Aware Constant) across all New & Old strata
    ax2 = axes[1]
    b_keys = [
        ("New_Top25_Hard", "New Top-25\n(Hard)"),
        ("New_Mid50", "New Mid-50"),
        ("New_Bottom25_Ceiling", "New Bot-25\n(Ceiling)"),
        ("Old_T1_Hard25", "Old T1\n(Hard 25)"),
        ("Old_T2_Mid25", "Old T2\n(Mid 25)"),
        ("Old_T3_LowUncert25", "Old T3\n(LowUnc 25)"),
    ]
    xb = np.arange(len(b_keys))
    pts = [strata_res[k]["models"]["candidate-fsc-v1"]["dRPS_vs_set_constant"] for k, _ in b_keys]
    los = [pts[i] - strata_res[k]["models"]["candidate-fsc-v1"]["dRPS_ci95"][0] for i, (k, _) in enumerate(b_keys)]
    his = [strata_res[k]["models"]["candidate-fsc-v1"]["dRPS_ci95"][1] - pts[i] for i, (k, _) in enumerate(b_keys)]
    ax2.errorbar(xb, pts, yerr=[los, his], fmt="s", capsize=5, color="#1b9e77", linewidth=1.8, markersize=6.5, label="candidate-fsc-v1 dRPS (95% CI)")
    ax2.axhline(0.0, color="black", linestyle=":", linewidth=1.3, label="Zero gain (dRPS = 0)")
    ax2.set_xticks(xb)
    ax2.set_xticklabels([lbl for _, lbl in b_keys], fontsize=8)
    ax2.set_ylabel("Paired dRPS vs fold-wise set-aware constant")
    ax2.set_title("B. Hard-Stratum vs Ceiling RPS Gain (Diagnostic)")
    ax2.grid(True, linestyle="--", alpha=0.5)
    ax2.legend(loc="lower right", fontsize=8)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all() -> dict:
    verified_hashes = verify_pins()
    D = load_panel()
    item_to_idx = {str(D["item"][i]): i for i in range(D["n"])}

    # Primary New-cohort strata from Exp 30 CSV (ranks 1..25, 26..75, 76..100)
    exp30_sorted = sorted(D["exp30_rows"], key=lambda r: int(r["rank"]))
    new_top25_idx = np.array([item_to_idx[r["item_id"]] for r in exp30_sorted[:25]], dtype=int)
    new_mid50_idx = np.array([item_to_idx[r["item_id"]] for r in exp30_sorted[25:75]], dtype=int)
    new_bot25_idx = np.array([item_to_idx[r["item_id"]] for r in exp30_sorted[75:]], dtype=int)

    # Purely count-free sensitivity on New 100 (disagreement_std + non_ceiling_uncertainty)
    cf_sorted = sorted(
        D["exp30_rows"],
        key=lambda r: (-(float(r["disagreement_std"]) + float(r["non_ceiling_uncertainty"])), r["item_id"]),
    )
    cf_top25_idx = np.array([item_to_idx[r["item_id"]] for r in cf_sorted[:25]], dtype=int)

    # Old-cohort H3-free 5-judge tertiles (25 + 25 + 25)
    old_all_idx = np.where(D["set"] == "old")[0]
    old_sorted = sorted(old_all_idx.tolist(), key=lambda i: (-float(D["h3_free_5judge_uncertainty"][i]), str(D["item"][i])))
    old_t1_idx = np.array(old_sorted[:25], dtype=int)
    old_t2_idx = np.array(old_sorted[25:50], dtype=int)
    old_t3_idx = np.array(old_sorted[50:], dtype=int)

    if len(set(new_top25_idx) | set(new_mid50_idx) | set(new_bot25_idx)) != 100:
        raise RuntimeError("New strata do not partition 100 items")
    if len(set(old_t1_idx) | set(old_t2_idx) | set(old_t3_idx)) != 75:
        raise RuntimeError("Old tertiles do not partition 75 items")

    strata_defs = [
        ("New_Top25_Hard", new_top25_idx),
        ("New_Mid50", new_mid50_idx),
        ("New_Bottom25_Ceiling", new_bot25_idx),
        ("New_CountFree_Top25_Sensitivity", cf_top25_idx),
        ("Old_T1_Hard25", old_t1_idx),
        ("Old_T2_Mid25", old_t2_idx),
        ("Old_T3_LowUncert25", old_t3_idx),
        ("Pooled_Hard50_NewTop25_plus_OldT1", np.concatenate([new_top25_idx, old_t1_idx])),
    ]
    strata_res = {}
    for sname, s_idx in strata_defs:
        strata_res[sname] = evaluate_stratum(
            idx=s_idx,
            tasks_all=D["task"],
            C_all=D["C"],
            P_all=D["P"],
            forecasts_all=D["forecasts"],
            baseline_key="foldwise_set_aware_constant",
            draws=DRAWS,
            seed=SEED,
        )

    # Verify Exp 30 published five-counts on New Top-25 (21/61) and New Bottom-25 (66/70)
    if (strata_res["New_Top25_Hard"]["n_fives"], strata_res["New_Top25_Hard"]["n_ratings"]) != (21, 61):
        raise RuntimeError(f"Exp 30 Top-25 five-count mismatch: {strata_res['New_Top25_Hard']['n_fives']}/{strata_res['New_Top25_Hard']['n_ratings']}")
    if (strata_res["New_Bottom25_Ceiling"]["n_fives"], strata_res["New_Bottom25_Ceiling"]["n_ratings"]) != (66, 70):
        raise RuntimeError(f"Exp 30 Bottom-25 five-count mismatch: {strata_res['New_Bottom25_Ceiling']['n_fives']}/{strata_res['New_Bottom25_Ceiling']['n_ratings']}")

    # 11-30 254-rating sensitivity on New Top-25
    res_1130_top25 = evaluate_stratum(
        idx=new_top25_idx,
        tasks_all=D["task"],
        C_all=D["C_1130"],
        P_all=D["P_1130"],
        forecasts_all=D["forecasts"],
        baseline_key="foldwise_set_aware_constant",
        draws=DRAWS,
        seed=SEED,
    )

    # 20-task exp27_split test subset restricted to New Top-25 (9 items) + Old T1 test items
    fit_idx = np.where(D["split"] != "test")[0]
    te_idx = np.where(D["split"] == "test")[0]
    f8_mod = Ordinal(F8_FEATURES, alpha=0.0, m=0.0, objective="ce", const_mode="pooled").fit(D, fit_idx)
    q_f8_all = np.zeros((D["n"], 6), dtype=np.float64)
    q_f8_all[te_idx] = f8_mod.predict(D, te_idx, temperature=1.0)
    per_set_const = {s: marginal(D["C"][fit_idx][D["set"][fit_idx] == s]) for s in ("old", "new")}
    q_set_const_all = np.stack([per_set_const[s] for s in D["set"]])
    te_new_top25 = np.array([i for i in new_top25_idx if D["split"][i] == "test"], dtype=int)
    te_hard_pooled = np.array([i for i in np.concatenate([new_top25_idx, old_t1_idx]) if D["split"][i] == "test"], dtype=int)

    test_f8_strata = {
        "Test_New_Top25_Subset": evaluate_stratum(
            te_new_top25, D["task"], D["C"], D["P"],
            {"exp27_set_aware_constant": q_set_const_all, "F8": q_f8_all},
            "exp27_set_aware_constant", draws=DRAWS, seed=SEED,
        ),
        "Test_Pooled_Hard_Subset": evaluate_stratum(
            te_hard_pooled, D["task"], D["C"], D["P"],
            {"exp27_set_aware_constant": q_set_const_all, "F8": q_f8_all},
            "exp27_set_aware_constant", draws=DRAWS, seed=SEED,
        ),
    }

    # Adjudicate pre-registered H1 and H2
    cand_top = strata_res["New_Top25_Hard"]["models"]["candidate-fsc-v1"]
    cand_bot = strata_res["New_Bottom25_Ceiling"]["models"]["candidate-fsc-v1"]
    h1_pass = bool(cand_top["beats_set_constant"])
    h2_pass = bool(
        cand_bot["RPS"] <= 0.030
        and abs(cand_bot["dRPS_vs_set_constant"]) < abs(cand_top["dRPS_vs_set_constant"])
    )
    overall_verdict = (
        "PASS (diagnostic, exploratory)"
        if (h1_pass and h2_pass)
        else "FAIL (diagnostic, exploratory): no statistically separated RPS gain on the hard top-25 stratum"
    )

    out_dir = EXP_DIR / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    make_figure(strata_res, out_dir / "fig_n4_hard_vs_ceiling.png")

    csv_path = out_dir / "n4_summary_table_12-01-2026.csv"
    with csv_path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow([
            "stratum", "model", "n_tasks", "n_artifacts", "n_ratings", "five_rate",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_set_const", "dRPS_lo", "dRPS_hi",
            "dRPS_vs_oracle_stratum_loto",
            "bias_J_minus_H", "ICC_A1", "Spearman", "Pearson",
        ])
        for sname, sdict in strata_res.items():
            for mname, e in sdict["models"].items():
                w.writerow([
                    sname, mname, sdict["n_tasks"], sdict["n_artifacts"], sdict["n_ratings"], f"{sdict['five_rate']:.4f}",
                    f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                    f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                    f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_set_constant']:.6f}", f"{e['dRPS_ci95'][0]:.6f}", f"{e['dRPS_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_oracle_stratum_loto']:.6f}",
                    f"{e['bias_judge_minus_human']:.6f}", f"{e['ICC_A1']:.6f}",
                    f"{e['Spearman']:.6f}" if e["Spearman"] is not None else "undefined",
                    f"{e['Pearson']:.6f}" if e["Pearson"] is not None else "undefined",
                ])

    payload = {
        "experiment": "37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026",
        "date": "12-01-2026",
        "status": "diagnostic, not confirmation (exploratory small-stratum check)",
        "harness_and_model": "no model, python on skampere1 (cached frontier judge forecasts from Exps 25, 27, 28, 29, 30, 34)",
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "pinned_sha256": verified_hashes,
        "completeness_gate": {
            "new_items_partitioned": 100,
            "old_items_partitioned": 75,
            "total_ratings_445": 445,
            "failed_or_skipped_cells": 0,
        },
        "hypotheses": {
            "H1_candidate_beats_set_constant_on_New_Top25": {
                "pass": h1_pass,
                "candidate_RPS": cand_top["RPS"],
                "set_constant_RPS": strata_res["New_Top25_Hard"]["models"]["foldwise_set_aware_constant"]["RPS"],
                "oracle_stratum_loto_RPS": strata_res["New_Top25_Hard"]["models"]["oracle_within_stratum_loto_constant"]["RPS"],
                "dRPS_vs_set_constant": cand_top["dRPS_vs_set_constant"],
                "dRPS_ci95": cand_top["dRPS_ci95"],
                "dCE_vs_set_constant": cand_top["dCE_vs_set_constant"],
                "dCE_ci95": cand_top["dCE_ci95"],
                "dTVD_vs_set_constant": cand_top["dTVD_vs_set_constant"],
                "dTVD_ci95": cand_top["dTVD_ci95"],
                "dRPS_vs_oracle_stratum_loto": cand_top["dRPS_vs_oracle_stratum_loto"],
                "dRPS_vs_oracle_stratum_loto_ci95": cand_top["dRPS_vs_oracle_stratum_loto_ci95"],
            },
            "H2_ceiling_compression_on_New_Bottom25": {
                "pass": h2_pass,
                "candidate_RPS": cand_bot["RPS"],
                "set_constant_RPS": strata_res["New_Bottom25_Ceiling"]["models"]["foldwise_set_aware_constant"]["RPS"],
                "dRPS_vs_set_constant": cand_bot["dRPS_vs_set_constant"],
                "dRPS_ci95": cand_bot["dRPS_ci95"],
                "ci_includes_zero": bool(cand_bot["dRPS_ci95"][0] <= 0.0 <= cand_bot["dRPS_ci95"][1]),
            },
            "overall_verdict": overall_verdict,
        },
        "strata_445": strata_res,
        "new_top25_1130_254ratings_sensitivity": res_1130_top25,
        "exp27_test_f8_hard_subsets": test_f8_strata,
    }
    (out_dir / "n4_hard_stratum_12-01-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


if __name__ == "__main__":
    res = run_all()
    print("Verdict:", res["hypotheses"]["overall_verdict"])
    print("H1:", json.dumps(res["hypotheses"]["H1_candidate_beats_set_constant_on_New_Top25"], indent=2))
    print("H2:", json.dumps(res["hypotheses"]["H2_ceiling_compression_on_New_Bottom25"], indent=2))
