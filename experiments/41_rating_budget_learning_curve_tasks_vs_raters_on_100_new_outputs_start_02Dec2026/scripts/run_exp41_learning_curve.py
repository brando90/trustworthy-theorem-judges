#!/usr/bin/env python3
"""Experiment 41: Rating-budget learning curve and variance decomposition on 100 new outputs.

Subsamples ratings per file (r in {1, 2, 3, 4(=all)}) and tasks (m in {10, 15, 20, 25})
on the 100 new-cohort frontier artifacts (25 tasks, 250 DEV_HISTORY_445 ratings + 11-30 254-rating
sensitivity), reporting 10,000-draw task-cluster bootstrap 95% interval widths for dRPS, dCE, dTVD
against foldwise_set_aware_constant, and separating "more tasks" from "more raters per file" via
exact two-level and three-level variance decompositions.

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

EXP27_DIR = ROOT / "experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import ce, rps, smooth, tvd  # noqa: E402

SEED = 20261127
BOOT_DRAWS = 10000
SUBSAMPLE_REPS = 250
TASK_GRID = (10, 15, 20, 25)
RATER_CAPS = (1, 2, 3, 4)
SCORES = np.arange(6, dtype=np.float64)
EYE6 = np.eye(6, dtype=np.float64)

PINNED_FILES = {
    "artifacts_445": (
        EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv",
        "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    ),
    "candidate_fsc_v1_preds": (
        EXP29_DIR / "candidate_judge_v1/per_artifact_predictions.csv",
        "a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8",
    ),
    "phase0_oof_forecasts": (
        EXP34_DIR / "results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv",
        "dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98",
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


def batch_task_bootstrap_summary(
    task_sums: np.ndarray,
    task_counts: np.ndarray | None = None,
    draws: int = BOOT_DRAWS,
    seed: int = SEED,
) -> dict[str, float]:
    """Run draws-resamples task-cluster bootstrap across R replicate rows of m tasks.

    task_sums: shape (R, m) — sum of item values per task (or task means if task_counts is None).
    task_counts: optional shape (R, m) — item count per task.
    """
    S = np.asarray(task_sums, dtype=np.float64)
    if S.ndim == 1:
        S = S[None, :]
    R, m = S.shape
    rng = np.random.default_rng(seed)
    picks = rng.integers(0, m, size=(draws, m))  # (draws, m)

    if task_counts is None:
        pts = S.mean(axis=1)  # (R,)
        # Evaluate in small R batches so memory stays < 25 MB
        lo = np.empty(R, dtype=np.float64)
        hi = np.empty(R, dtype=np.float64)
        step = 50
        for start in range(0, R, step):
            sub = S[start : start + step]  # (b, m)
            boot = sub[:, picks].mean(axis=2)  # (b, draws)
            lo[start : start + step] = np.percentile(boot, 2.5, axis=1)
            hi[start : start + step] = np.percentile(boot, 97.5, axis=1)
    else:
        K = np.asarray(task_counts, dtype=np.float64)
        if K.ndim == 1:
            K = K[None, :]
        pts = S.sum(axis=1) / K.sum(axis=1)
        lo = np.empty(R, dtype=np.float64)
        hi = np.empty(R, dtype=np.float64)
        step = 50
        for start in range(0, R, step):
            sub_s = S[start : start + step]
            sub_k = K[start : start + step]
            boot = sub_s[:, picks].sum(axis=2) / sub_k[:, picks].sum(axis=2)
            lo[start : start + step] = np.percentile(boot, 2.5, axis=1)
            hi[start : start + step] = np.percentile(boot, 97.5, axis=1)

    widths = hi - lo
    return {
        "n_replicates": int(R),
        "mean_point": float(np.mean(pts)),
        "sd_point_across_replicates": float(np.std(pts, ddof=1)) if R > 1 else 0.0,
        "mean_ci95_lo": float(np.mean(lo)),
        "mean_ci95_hi": float(np.mean(hi)),
        "median_ci95_hi": float(np.median(hi)),
        "mean_ci95_width": float(np.mean(widths)),
        "median_ci95_width": float(np.median(widths)),
        "sd_ci95_width": float(np.std(widths, ddof=1)) if R > 1 else 0.0,
        "share_upper_lt_0": float(np.mean(hi < 0.0)),
    }


def decompose_three_level_variance(
    tasks: np.ndarray,
    per_item_rating_deltas: list[list[float]],
) -> dict[str, float]:
    """Hierarchical ANOVA + exact finite-rater noise decomposition on balanced K-per-task items.

    per_item_rating_deltas[i] holds the n_i single-rating delta values delta_{tij} whose mean equals d_{ti}.
    """
    ut = sorted(set(tasks.tolist()))
    T = len(ut)
    N = len(tasks)
    K_float = N / T
    item_means = np.array([float(np.mean(x)) for x in per_item_rating_deltas], dtype=np.float64)
    n_raters = np.array([len(x) for x in per_item_rating_deltas], dtype=np.float64)
    if np.any(n_raters < 2):
        raise RuntimeError("Need >= 2 raters per file to estimate within-file rater variance")

    # Within-file unbiased variance s^2_{ti} and sampling variance s^2_{ti} / n_{ti}
    s2_rater_per_file = np.array(
        [float(np.var(x, ddof=1)) if len(x) > 1 else 0.0 for x in per_item_rating_deltas],
        dtype=np.float64,
    )
    v_sampling_per_file = s2_rater_per_file / n_raters
    mean_s2_rater = float(np.mean(s2_rater_per_file))
    mean_v_rater_file = float(np.mean(v_sampling_per_file))

    grand_mean = float(np.mean(item_means))
    task_means = np.array([float(np.mean(item_means[tasks == t])) for t in ut], dtype=np.float64)
    task_sizes = np.array([int(np.sum(tasks == t)) for t in ut], dtype=int)
    if len(set(task_sizes.tolist())) != 1:
        raise RuntimeError(f"Expected balanced K files per task, got {set(task_sizes.tolist())}")
    K = int(task_sizes[0])

    msb_task = float(K * np.sum((task_means - grand_mean) ** 2) / (T - 1))
    ssw = 0.0
    for idx_t, t in enumerate(ut):
        vals = item_means[tasks == t]
        ssw += float(np.sum((vals - task_means[idx_t]) ** 2))
    msw_within_task = float(ssw / (T * (K - 1)))

    var_between_obs = (msb_task - msw_within_task) / K
    var_within_obs = msw_within_task
    var_between_pos = max(0.0, var_between_obs)
    icc_task_obs = var_between_pos / (var_between_pos + var_within_obs) if (var_between_pos + var_within_obs) > 0 else 0.0

    # Subtract finite-rater sampling noise from within-task variance and task-mean variance
    var_cand_true = max(0.0, var_within_obs - mean_v_rater_file)
    var_task_mean_obs = msb_task / K  # equals sample variance of task_means (ddof=1)
    var_rater_in_task_mean = mean_v_rater_file / K
    var_task_mean_inf_raters = max(0.0, var_task_mean_obs - var_rater_in_task_mean)
    rater_share_task_mean = (
        var_rater_in_task_mean / var_task_mean_obs if var_task_mean_obs > 0 else 0.0
    )
    between_share_task_mean = (
        var_between_pos / var_task_mean_obs if var_task_mean_obs > 0 else 0.0
    )
    cand_true_share_task_mean = (
        (var_cand_true / K) / var_task_mean_obs if var_task_mean_obs > 0 else 0.0
    )
    width_ratio_inf_raters = float(np.sqrt(var_task_mean_inf_raters / var_task_mean_obs)) if var_task_mean_obs > 0 else 1.0

    return {
        "n_tasks": T,
        "files_per_task": K,
        "n_files": N,
        "mean_raters_per_file": float(np.mean(n_raters)),
        "harmonic_mean_raters_per_file": float(N / np.sum(1.0 / n_raters)),
        "grand_mean": grand_mean,
        "msb_task": msb_task,
        "msw_within_task": msw_within_task,
        "var_between_task_untruncated": var_between_obs,
        "var_between_task_observed": var_between_pos,
        "var_within_task_observed": var_within_obs,
        "icc_between_task_observed": icc_task_obs,
        "mean_within_file_rater_var_s2": mean_s2_rater,
        "mean_file_rater_sampling_var": mean_v_rater_file,
        "var_candidate_within_task_true_est": var_cand_true,
        "var_task_mean_observed": var_task_mean_obs,
        "var_task_mean_from_finite_raters": var_rater_in_task_mean,
        "var_task_mean_at_infinite_raters": var_task_mean_inf_raters,
        "between_task_share_of_task_mean_var": between_share_task_mean,
        "true_candidate_share_of_task_mean_var": cand_true_share_task_mean,
        "rater_share_of_task_mean_var": rater_share_task_mean,
        "asymptotic_width_multiplier_infinite_raters": width_ratio_inf_raters,
    }


def decompose_two_level_general(tasks: np.ndarray, item_vals: np.ndarray) -> dict[str, float]:
    """Two-level between-task vs within-task ANOVA for arbitrary metric (including nonlinear dTVD)."""
    ut = sorted(set(tasks.tolist()))
    T = len(ut)
    N = len(tasks)
    K = N // T
    grand = float(np.mean(item_vals))
    tmeans = np.array([float(np.mean(item_vals[tasks == t])) for t in ut], dtype=np.float64)
    msb = float(K * np.sum((tmeans - grand) ** 2) / (T - 1))
    ssw = sum(float(np.sum((item_vals[tasks == t] - tmeans[i]) ** 2)) for i, t in enumerate(ut))
    msw = float(ssw / (T * (K - 1)))
    vb = max(0.0, (msb - msw) / K)
    vw = msw
    return {
        "grand_mean": grand,
        "msb_task": msb,
        "msw_within_task": msw,
        "var_between_task": vb,
        "var_within_task": vw,
        "between_share_of_item_var": vb / (vb + vw) if (vb + vw) > 0 else 0.0,
        "between_share_of_task_mean_var": vb / (msb / K) if msb > 0 else 0.0,
        "within_div_K_share_of_task_mean_var": ((msw / K) / (msb / K)) if msb > 0 else 0.0,
    }


def run_learning_curve_track_a(
    tasks: np.ndarray,
    ratings_per_item: list[np.ndarray],
    Q: np.ndarray,
    Q_const: np.ndarray,
    seed: int = SEED,
) -> dict[str, dict]:
    """Track A: 100 new files across 25 tasks; cap r in {1,2,3,4(all)} x m in {10,15,20,25}."""
    ut = sorted(set(tasks.tolist()))
    T = len(ut)
    task_to_items = [np.where(tasks == t)[0] for t in ut]
    rng = np.random.default_rng(seed)

    r_const = rps(EYE6, Q_const[:, None, :])  # (N, 6)
    c_const = ce(EYE6, Q_const[:, None, :])
    r_mod = rps(EYE6, Q[:, None, :])
    c_mod = ce(EYE6, Q[:, None, :])

    max_n = max(len(x) for x in ratings_per_item)
    out = {}
    for m in TASK_GRID:
        for r_cap in RATER_CAPS:
            is_exact_full = (m == T) and (r_cap >= max_n)
            n_reps = 1 if is_exact_full else SUBSAMPLE_REPS

            t_drps = np.empty((n_reps, m), dtype=np.float64)
            t_dce = np.empty((n_reps, m), dtype=np.float64)
            t_dtvd = np.empty((n_reps, m), dtype=np.float64)
            total_sampled_ratings = 0

            for rep in range(n_reps):
                if m == T:
                    chosen_t = np.arange(T)
                else:
                    chosen_t = np.sort(rng.choice(T, size=m, replace=False))

                for j, tidx in enumerate(chosen_t):
                    ix_items = task_to_items[tidx]
                    P_sub = np.zeros((len(ix_items), 6), dtype=np.float64)
                    for k_loc, ii in enumerate(ix_items):
                        rats = ratings_per_item[ii]
                        take = min(r_cap, len(rats))
                        if take == len(rats):
                            picked = rats
                        else:
                            picked = rng.choice(rats, size=take, replace=False)
                        total_sampled_ratings += len(picked)
                        P_sub[k_loc] = np.bincount(picked, minlength=6) / len(picked)
                    t_drps[rep, j] = float((rps(P_sub, Q[ix_items]) - rps(P_sub, Q_const[ix_items])).mean())
                    t_dce[rep, j] = float((ce(P_sub, Q[ix_items]) - ce(P_sub, Q_const[ix_items])).mean())
                    t_dtvd[rep, j] = float((tvd(P_sub, Q[ix_items]) - tvd(P_sub, Q_const[ix_items])).mean())

            # Use SEED directly on exact full (m=25, r=4) so CI matches Exp 34/35/40 bit-identically
            boot_seed = SEED if is_exact_full else (SEED + 1000 * m + 10 * r_cap)
            key = f"m{m}_r{r_cap}"
            out[key] = {
                "m_tasks": m,
                "r_cap": r_cap,
                "mean_total_ratings": total_sampled_ratings / n_reps,
                "exact_full_sample": is_exact_full,
                "dRPS": batch_task_bootstrap_summary(t_drps, draws=BOOT_DRAWS, seed=boot_seed),
                "dCE": batch_task_bootstrap_summary(t_dce, draws=BOOT_DRAWS, seed=boot_seed),
                "dTVD": batch_task_bootstrap_summary(t_dtvd, draws=BOOT_DRAWS, seed=boot_seed),
            }
            # Suppress unused lint on precomputed one-hot tables kept for symmetry
            _ = (r_const, c_const, r_mod, c_mod)
    return out


def run_uniform_depth_track_b(
    tasks: np.ndarray,
    ratings_per_item: list[np.ndarray],
    Q: np.ndarray,
    Q_const: np.ndarray,
    seed: int = SEED,
) -> dict[str, object]:
    """Track B: Restrict to the 48 files with >= 3 ratings so r=1,2,3 is exact uniform depth."""
    keep_mask = np.array([len(x) >= 3 for x in ratings_per_item], dtype=bool)
    keep_idx = np.where(keep_mask)[0]
    sub_tasks = tasks[keep_idx]
    ut = sorted(set(sub_tasks.tolist()))
    T_sub = len(ut)
    task_groups = [keep_idx[sub_tasks == t] for t in ut]
    rng = np.random.default_rng(seed + 777)

    by_r = {}
    for r_exact in (1, 2, 3):
        n_reps = SUBSAMPLE_REPS
        t_sums_rps = np.empty((n_reps, T_sub), dtype=np.float64)
        t_sums_ce = np.empty((n_reps, T_sub), dtype=np.float64)
        t_sums_tvd = np.empty((n_reps, T_sub), dtype=np.float64)
        t_cnts = np.empty((n_reps, T_sub), dtype=np.float64)

        for rep in range(n_reps):
            for j, g_idx in enumerate(task_groups):
                P_sub = np.zeros((len(g_idx), 6), dtype=np.float64)
                for k_loc, ii in enumerate(g_idx):
                    rats = ratings_per_item[ii]
                    picked = rats if len(rats) == r_exact else rng.choice(rats, size=r_exact, replace=False)
                    P_sub[k_loc] = np.bincount(picked, minlength=6) / len(picked)
                t_sums_rps[rep, j] = float((rps(P_sub, Q[g_idx]) - rps(P_sub, Q_const[g_idx])).sum())
                t_sums_ce[rep, j] = float((ce(P_sub, Q[g_idx]) - ce(P_sub, Q_const[g_idx])).sum())
                t_sums_tvd[rep, j] = float((tvd(P_sub, Q[g_idx]) - tvd(P_sub, Q_const[g_idx])).sum())
                t_cnts[rep, j] = float(len(g_idx))

        bseed = SEED + 5000 + r_exact
        by_r[f"r{r_exact}"] = {
            "r_exact": r_exact,
            "n_files": int(len(keep_idx)),
            "n_tasks": T_sub,
            "total_ratings_per_rep": int(len(keep_idx) * r_exact),
            "dRPS": batch_task_bootstrap_summary(t_sums_rps, t_cnts, draws=BOOT_DRAWS, seed=bseed),
            "dCE": batch_task_bootstrap_summary(t_sums_ce, t_cnts, draws=BOOT_DRAWS, seed=bseed),
            "dTVD": batch_task_bootstrap_summary(t_sums_tvd, t_cnts, draws=BOOT_DRAWS, seed=bseed),
        }

    # Explicit descriptive accounting for r=4 files (2 files across 2 tasks -> below 5-task bootstrap gate)
    r4_idx = np.where([len(x) >= 4 for x in ratings_per_item])[0]
    P_r4 = np.array([np.bincount(ratings_per_item[i], minlength=6) / len(ratings_per_item[i]) for i in r4_idx])
    r4_desc = {
        "n_files": int(len(r4_idx)),
        "n_tasks": int(len(set(tasks[r4_idx].tolist()))),
        "status": "descriptive_only_below_5_task_standalone_bootstrap_gate",
        "point_dRPS": float((rps(P_r4, Q[r4_idx]) - rps(P_r4, Q_const[r4_idx])).mean()) if len(r4_idx) else None,
        "point_dCE": float((ce(P_r4, Q[r4_idx]) - ce(P_r4, Q_const[r4_idx])).mean()) if len(r4_idx) else None,
        "point_dTVD": float((tvd(P_r4, Q[r4_idx]) - tvd(P_r4, Q_const[r4_idx])).mean()) if len(r4_idx) else None,
    }
    return {"ge3_files_uniform_subsampling": by_r, "ge4_files_descriptive": r4_desc}


def make_figure(track_a_cand: dict, track_a_fg8: dict, var_cand: dict, var_fg8: dict, out_path: Path) -> None:
    fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.4), dpi=180)

    # Panel A: dRPS 95% CI width vs number of tasks m (for r=1, r=2, r=4/all)
    ax = axes[0]
    ms = list(TASK_GRID)
    for r_cap, lbl, ls, col in (
        (1, "cand-fsc-v1 (r=1)", "--", "#d95f02"),
        (2, "cand-fsc-v1 (r=2)", "-.", "#7570b3"),
        (4, "cand-fsc-v1 (all r<=4)", "-", "#1b9e77"),
    ):
        ws = [track_a_cand[f"m{m}_r{r_cap}"]["dRPS"]["mean_ci95_width"] for m in ms]
        ax.plot(ms, ws, marker="o", linestyle=ls, color=col, linewidth=2.0, label=lbl)
    ws_fg8 = [track_a_fg8[f"m{m}_r4"]["dRPS"]["mean_ci95_width"] for m in ms]
    ax.plot(ms, ws_fg8, marker="s", linestyle="-", color="#e7298a", linewidth=2.0, label="FG8_3fam (all r<=4)")
    ax.set_xticks(ms)
    ax.set_xlabel("Subsampled tasks m (of 25 new tasks)")
    ax.set_ylabel("Mean 95% task-bootstrap CI width (dRPS)")
    ax.set_title("A. dRPS CI Width vs Tasks m", fontsize=10)
    ax.grid(True, linestyle="--", alpha=0.5)
    ax.legend(loc="upper right", fontsize=7.8)

    # Panel B: dRPS 95% CI width vs rater cap r at fixed m=25 (Track A 100 files + Track B 48 >=3-rater files)
    ax2 = axes[1]
    rs = list(RATER_CAPS)
    w_cand_r = [track_a_cand[f"m25_r{r}"]["dRPS"]["mean_ci95_width"] for r in rs]
    w_fg8_r = [track_a_fg8[f"m25_r{r}"]["dRPS"]["mean_ci95_width"] for r in rs]
    ax2.plot(rs, w_cand_r, marker="o", color="#1b9e77", linewidth=2.2, label="cand-fsc-v1 (m=25, 100 files)")
    ax2.plot(rs, w_fg8_r, marker="s", color="#e7298a", linewidth=2.2, label="FG8_3fam (m=25, 100 files)")
    ax2.axhline(
        w_cand_r[-1] * var_cand["asymptotic_width_multiplier_infinite_raters"],
        color="#1b9e77",
        linestyle=":",
        linewidth=1.5,
        label="cand-fsc-v1 r→∞ limit (m=25)",
    )
    ax2.set_xticks(rs)
    ax2.set_xticklabels(["1", "2", "3", "4 (all)"])
    ax2.set_ylim(0.0, max(max(w_cand_r), max(w_fg8_r)) * 1.25)
    ax2.set_xlabel("Max ratings per file r (at fixed m = 25 tasks)")
    ax2.set_ylabel("Mean 95% task-bootstrap CI width (dRPS)")
    ax2.set_title("B. dRPS CI Width vs Raters/File r", fontsize=10)
    ax2.grid(True, linestyle="--", alpha=0.5)
    ax2.legend(loc="lower right", fontsize=7.8)

    # Panel C: 3-level decomposition of task-mean dRPS variance
    ax3 = axes[2]
    x3 = np.arange(2)
    b_sh = [var_cand["between_task_share_of_task_mean_var"] * 100.0, var_fg8["between_task_share_of_task_mean_var"] * 100.0]
    c_sh = [var_cand["true_candidate_share_of_task_mean_var"] * 100.0, var_fg8["true_candidate_share_of_task_mean_var"] * 100.0]
    r_sh = [var_cand["rater_share_of_task_mean_var"] * 100.0, var_fg8["rater_share_of_task_mean_var"] * 100.0]
    ax3.bar(x3, b_sh, width=0.5, color="#d95f02", label="Between-task (irreducible by r)")
    ax3.bar(x3, c_sh, width=0.5, bottom=b_sh, color="#7570b3", label="Candidate/4 within task (irreducible by r)")
    ax3.bar(x3, r_sh, width=0.5, bottom=np.array(b_sh) + np.array(c_sh), color="#66a61e", label="Finite-rater noise (shrinks as 1/r)")
    ax3.set_xticks(x3)
    ax3.set_xticklabels(["candidate-fsc-v1", "FG8_3fam_struct"], fontsize=9)
    ax3.set_ylim(0.0, 108.0)
    ax3.set_ylabel("Share of task-mean dRPS variance (%)")
    ax3.set_title("C. Variance Decomposition (25 New Tasks)", fontsize=10)
    ax3.grid(True, linestyle="--", alpha=0.5)
    ax3.legend(loc="upper right", fontsize=7.5)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all(out_dir: Path) -> dict:
    verified_hashes = verify_pins()

    rows = [r for r in csv.DictReader(PINNED_FILES["artifacts_445"][0].open(newline="")) if r["set"] == "new"]
    if len(rows) != 100:
        raise RuntimeError(f"Expected 100 new artifacts, got {len(rows)}")
    items = np.array([r["item"] for r in rows])
    tasks = np.array([r["task"] for r in rows])
    ratings_250 = [np.array([int(x) for x in r["ratings_all"].split()], dtype=np.int64) for r in rows]
    tot_250 = sum(len(x) for x in ratings_250)
    if tot_250 != 250:
        raise RuntimeError(f"Expected 250 new ratings, got {tot_250}")

    C_250 = np.array([np.bincount(x, minlength=6) for x in ratings_250], dtype=np.float64)
    P_250 = C_250 / C_250.sum(axis=1, keepdims=True)
    depth_counts_250 = {str(k): int(sum(len(x) == k for x in ratings_250)) for k in (1, 2, 3, 4)}

    # Also load 11-30 254-rating new snapshot
    r1130_map = {
        r["item"]: np.array([int(x) for x in r["ratings_sorted_0to5_rater_identity_removed"].split()], dtype=np.int64)
        for r in csv.DictReader(PINNED_FILES["rescore_1130_new"][0].open(newline=""))
    }
    ratings_254 = [r1130_map[it] for it in items]
    depth_counts_254 = {str(k): int(sum(len(x) == k for x in ratings_254)) for k in (1, 2, 3, 4)}
    C_254 = np.array([np.bincount(x, minlength=6) for x in ratings_254], dtype=np.float64)
    P_254 = C_254 / C_254.sum(axis=1, keepdims=True)

    cand_map = {
        r["item"]: np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64)
        for r in csv.DictReader(PINNED_FILES["candidate_fsc_v1_preds"][0].open(newline=""))
    }
    Q_cand = np.stack([cand_map[it] for it in items])

    by_model: dict[str, dict[str, np.ndarray]] = {}
    for r in csv.DictReader(PINNED_FILES["phase0_oof_forecasts"][0].open(newline="")):
        by_model.setdefault(r["model"], {})[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)], dtype=np.float64)
    Q_const = np.stack([by_model["constant_set"][it] for it in items])
    Q_fg8 = np.stack([by_model["FG8_3fam_struct"][it] for it in items])

    models = {
        "candidate-fsc-v1": Q_cand,
        "FG8_3fam_struct": Q_fg8,
    }

    # Baseline full-panel (m=25, 100 items, 250 ratings) metrics with 10,000-draw task-cluster bootstrap
    ut = sorted(set(tasks.tolist()))
    groups = [np.where(tasks == t)[0] for t in ut]
    rng_b = np.random.default_rng(SEED)
    boot_ix = [np.concatenate([groups[i] for i in rng_b.integers(0, len(ut), len(ut))]) for _ in range(BOOT_DRAWS)]
    y_250 = P_250 @ SCORES
    baseline_new100 = {}
    for mname, Q in {"foldwise_set_aware_constant": Q_const, **models}.items():
        rv, cv, tv = rps(P_250, Q), ce(P_250, Q), tvd(P_250, Q)
        drv = rv - rps(P_250, Q_const)
        dcv = cv - ce(P_250, Q_const)
        dtv = tv - tvd(P_250, Q_const)
        x = Q @ SCORES
        b_rps = [float(rv[ix].mean()) for ix in boot_ix]
        b_ce = [float(cv[ix].mean()) for ix in boot_ix]
        b_tvd = [float(tv[ix].mean()) for ix in boot_ix]
        b_drps = [float(drv[ix].mean()) for ix in boot_ix]
        b_dce = [float(dcv[ix].mean()) for ix in boot_ix]
        b_dtvd = [float(dtv[ix].mean()) for ix in boot_ix]
        b_sp = [spearman_safe(x[ix], y_250[ix]) for ix in boot_ix]
        b_pe = [pearson_safe(x[ix], y_250[ix]) for ix in boot_ix]
        baseline_new100[mname] = {
            "RPS": float(rv.mean()),
            "RPS_ci95": [float(np.percentile(b_rps, 2.5)), float(np.percentile(b_rps, 97.5))],
            "CE": float(cv.mean()),
            "CE_ci95": [float(np.percentile(b_ce, 2.5)), float(np.percentile(b_ce, 97.5))],
            "TVD": float(tv.mean()),
            "TVD_ci95": [float(np.percentile(b_tvd, 2.5)), float(np.percentile(b_tvd, 97.5))],
            "dRPS": float(drv.mean()),
            "dRPS_ci95": [float(np.percentile(b_drps, 2.5)), float(np.percentile(b_drps, 97.5))],
            "dCE": float(dcv.mean()),
            "dCE_ci95": [float(np.percentile(b_dce, 2.5)), float(np.percentile(b_dce, 97.5))],
            "dTVD": float(dtv.mean()),
            "dTVD_ci95": [float(np.percentile(b_dtvd, 2.5)), float(np.percentile(b_dtvd, 97.5))],
            "Spearman": spearman_safe(x, y_250),
            "Spearman_ci95": [float(np.percentile(b_sp, 2.5)), float(np.percentile(b_sp, 97.5))],
            "Pearson": pearson_safe(x, y_250),
            "Pearson_ci95": [float(np.percentile(b_pe, 2.5)), float(np.percentile(b_pe, 97.5))],
        }

    # Subsampling curves & variance decompositions
    track_a = {}
    track_b = {}
    var_decomp = {}
    var_decomp_254 = {}
    for mname, Q in models.items():
        track_a[mname] = run_learning_curve_track_a(tasks, ratings_250, Q, Q_const, seed=SEED)
        track_b[mname] = run_uniform_depth_track_b(tasks, ratings_250, Q, Q_const, seed=SEED)

        # Verify m=25, r=4 exact bootstrap matches baseline_new100 to < 1e-12
        ci_grid = [
            track_a[mname]["m25_r4"]["dRPS"]["mean_ci95_lo"],
            track_a[mname]["m25_r4"]["dRPS"]["mean_ci95_hi"],
        ]
        if max(abs(ci_grid[0] - baseline_new100[mname]["dRPS_ci95"][0]), abs(ci_grid[1] - baseline_new100[mname]["dRPS_ci95"][1])) > 1e-12:
            raise RuntimeError(f"Bootstrap alignment mismatch on {mname} m25_r4")

        # Three-level variance decomposition for linear dRPS and dCE + two-level for dTVD
        drps_per_rating = [
            (rps(EYE6[rats], Q[i : i + 1]) - rps(EYE6[rats], Q_const[i : i + 1])).tolist()
            for i, rats in enumerate(ratings_250)
        ]
        dce_per_rating = [
            (ce(EYE6[rats], Q[i : i + 1]) - ce(EYE6[rats], Q_const[i : i + 1])).tolist()
            for i, rats in enumerate(ratings_250)
        ]
        dtvd_items = tvd(P_250, Q) - tvd(P_250, Q_const)
        var_decomp[mname] = {
            "dRPS_three_level": decompose_three_level_variance(tasks, drps_per_rating),
            "dCE_three_level": decompose_three_level_variance(tasks, dce_per_rating),
            "dTVD_two_level": decompose_two_level_general(tasks, dtvd_items),
        }

        drps_per_rating_254 = [
            (rps(EYE6[rats], Q[i : i + 1]) - rps(EYE6[rats], Q_const[i : i + 1])).tolist()
            for i, rats in enumerate(ratings_254)
        ]
        var_decomp_254[mname] = {
            "max_abs_P_diff_254_vs_250": float(np.max(np.abs(P_254 - P_250))),
            "dRPS_three_level": decompose_three_level_variance(tasks, drps_per_rating_254),
        }

    # Adjudicate PREREG hypotheses H1, H2, H3
    w_m10_r2 = track_a["candidate-fsc-v1"]["m10_r2"]["dRPS"]["mean_ci95_width"]
    w_m25_r2 = track_a["candidate-fsc-v1"]["m25_r2"]["dRPS"]["mean_ci95_width"]
    w_m25_r1 = track_a["candidate-fsc-v1"]["m25_r1"]["dRPS"]["mean_ci95_width"]
    w_m25_r4 = track_a["candidate-fsc-v1"]["m25_r4"]["dRPS"]["mean_ci95_width"]
    task_width_ratio = w_m25_r2 / w_m10_r2
    rater_width_ratio = w_m25_r4 / w_m25_r1
    h1_pass = bool(task_width_ratio <= 0.70 and rater_width_ratio > 0.85)

    s_rater_cand = var_decomp["candidate-fsc-v1"]["dRPS_three_level"]["rater_share_of_task_mean_var"]
    s_rater_fg8 = var_decomp["FG8_3fam_struct"]["dRPS_three_level"]["rater_share_of_task_mean_var"]
    h2_pass = bool(s_rater_cand < 0.15 and s_rater_fg8 < 0.15)

    drps_shift_r1_r2 = abs(
        track_a["candidate-fsc-v1"]["m25_r1"]["dRPS"]["mean_point"]
        - track_a["candidate-fsc-v1"]["m25_r2"]["dRPS"]["mean_point"]
    )
    dtvd_shift_r1_r2 = abs(
        track_a["candidate-fsc-v1"]["m25_r1"]["dTVD"]["mean_point"]
        - track_a["candidate-fsc-v1"]["m25_r2"]["dTVD"]["mean_point"]
    )
    h3_pass = bool(drps_shift_r1_r2 <= 0.002 and dtvd_shift_r1_r2 >= 0.01)

    overall_verdict = (
        "PASS — MORE TASKS DOMINATE (diagnostic)"
        if (h1_pass and h2_pass)
        else "FAIL — RATER DEPTH MATERIALLY NARROWS CI (diagnostic)"
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    make_figure(
        track_a["candidate-fsc-v1"],
        track_a["FG8_3fam_struct"],
        var_decomp["candidate-fsc-v1"]["dRPS_three_level"],
        var_decomp["FG8_3fam_struct"]["dRPS_three_level"],
        out_dir / "fig_exp41_learning_curve.png",
    )

    # Write flat CSV of Track A learning curve grid
    with (out_dir / "exp41_learning_curve_grid_12-02-2026.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "model", "m_tasks", "r_cap", "mean_total_ratings", "n_replicates",
            "dRPS_mean", "dRPS_ci95_width_mean", "dRPS_point_sd", "dRPS_share_hi_lt_0",
            "dCE_mean", "dCE_ci95_width_mean", "dCE_point_sd", "dCE_share_hi_lt_0",
            "dTVD_mean", "dTVD_ci95_width_mean", "dTVD_point_sd", "dTVD_share_hi_lt_0",
        ])
        for mname in ("candidate-fsc-v1", "FG8_3fam_struct"):
            for m in TASK_GRID:
                for r_cap in RATER_CAPS:
                    e = track_a[mname][f"m{m}_r{r_cap}"]
                    w.writerow([
                        mname, m, r_cap, f"{e['mean_total_ratings']:.2f}", e["dRPS"]["n_replicates"],
                        f"{e['dRPS']['mean_point']:.6f}", f"{e['dRPS']['mean_ci95_width']:.6f}", f"{e['dRPS']['sd_point_across_replicates']:.6f}", f"{e['dRPS']['share_upper_lt_0']:.4f}",
                        f"{e['dCE']['mean_point']:.6f}", f"{e['dCE']['mean_ci95_width']:.6f}", f"{e['dCE']['sd_point_across_replicates']:.6f}", f"{e['dCE']['share_upper_lt_0']:.4f}",
                        f"{e['dTVD']['mean_point']:.6f}", f"{e['dTVD']['mean_ci95_width']:.6f}", f"{e['dTVD']['sd_point_across_replicates']:.6f}", f"{e['dTVD']['share_upper_lt_0']:.4f}",
                    ])

    # Write flat CSV of variance decomposition
    with (out_dir / "exp41_variance_decomposition_12-02-2026.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "model", "metric", "grand_mean", "msb_task", "msw_within_task",
            "var_between_task", "var_within_task_obs", "var_file_rater_sampling",
            "var_task_mean_obs", "between_share_task_mean", "candidate_true_share_task_mean",
            "rater_share_task_mean", "asymptotic_width_mult_inf_raters",
        ])
        for mname in ("candidate-fsc-v1", "FG8_3fam_struct"):
            for met, key in (("dRPS", "dRPS_three_level"), ("dCE", "dCE_three_level")):
                d = var_decomp[mname][key]
                w.writerow([
                    mname, met, f"{d['grand_mean']:.6f}", f"{d['msb_task']:.8f}", f"{d['msw_within_task']:.8f}",
                    f"{d['var_between_task_observed']:.8f}", f"{d['var_within_task_observed']:.8f}", f"{d['mean_file_rater_sampling_var']:.8f}",
                    f"{d['var_task_mean_observed']:.8f}", f"{d['between_task_share_of_task_mean_var']:.6f}", f"{d['true_candidate_share_of_task_mean_var']:.6f}",
                    f"{d['rater_share_of_task_mean_var']:.6f}", f"{d['asymptotic_width_multiplier_infinite_raters']:.6f}",
                ])
            dt = var_decomp[mname]["dTVD_two_level"]
            w.writerow([
                mname, "dTVD_two_level", f"{dt['grand_mean']:.6f}", f"{dt['msb_task']:.8f}", f"{dt['msw_within_task']:.8f}",
                f"{dt['var_between_task']:.8f}", f"{dt['var_within_task']:.8f}", "n/a_nonlinear",
                f"{dt['msb_task']/4.0:.8f}", f"{dt['between_share_of_task_mean_var']:.6f}", f"{dt['within_div_K_share_of_task_mean_var']:.6f}",
                "n/a_nonlinear", "n/a_nonlinear",
            ])

    payload = {
        "experiment": "41_rating_budget_learning_curve_tasks_vs_raters_on_100_new_outputs_start_02Dec2026",
        "date": "12-02-2026",
        "status": "diagnostic, not confirmation",
        "no_dt": True,
        "not_lean_checked_proofs": True,
        "harness_and_model": {
            "analysis": "no model, python on skampere1",
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "matplotlib": matplotlib.__version__,
            "cached_judges": "candidate-fsc-v1 (Exp 29) and FG8_3fam_struct (Exp 34) OOF forecasts on 100 new frontier artifacts",
        },
        "seed": SEED,
        "bootstrap_draws": BOOT_DRAWS,
        "subsample_replicates": SUBSAMPLE_REPS,
        "completeness_gate": {
            "n_new_tasks_expected": 25,
            "n_new_tasks_scored": 25,
            "n_new_artifacts_expected": 100,
            "n_new_artifacts_scored": 100,
            "n_ratings_dev_history_445_new": 250,
            "file_rating_depth_counts_250": depth_counts_250,
            "n_ratings_1130_new": int(sum(len(x) for x in ratings_254)),
            "file_rating_depth_counts_254": depth_counts_254,
            "failed_or_skipped_entries": 0,
            "standalone_r4_note": "Only 2 files across 2 tasks have 4 ratings in DEV_HISTORY_445 (4 files in 11-30); reported descriptively in track_b.ge4_files_descriptive and retained in all Track A r=4 cells.",
        },
        "pinned_sha256": verified_hashes,
        "hypotheses": {
            "H1_task_scaling_dominates_rater_scaling": {
                "pass": h1_pass,
                "cand_width_m10_r2": w_m10_r2,
                "cand_width_m25_r2": w_m25_r2,
                "task_width_ratio_m25_over_m10_at_r2": task_width_ratio,
                "cand_width_m25_r1": w_m25_r1,
                "cand_width_m25_r4_all": w_m25_r4,
                "rater_width_ratio_r4_over_r1_at_m25": rater_width_ratio,
            },
            "H2_rater_noise_lt_15pct_of_task_mean_dRPS_variance": {
                "pass": h2_pass,
                "candidate_fsc_v1_rater_share": s_rater_cand,
                "FG8_3fam_struct_rater_share": s_rater_fg8,
            },
            "H3_linear_dRPS_unbiased_vs_nonlinear_dTVD_shift": {
                "pass": h3_pass,
                "abs_dRPS_shift_r1_vs_r2_m25": drps_shift_r1_r2,
                "abs_dTVD_shift_r1_vs_r2_m25": dtvd_shift_r1_r2,
            },
            "overall_verdict": overall_verdict,
        },
        "baseline_new100_panel": baseline_new100,
        "track_a_100files_grid": track_a,
        "track_b_uniform_ge3_and_r4": track_b,
        "variance_decomposition_250": var_decomp,
        "variance_decomposition_254_sensitivity": var_decomp_254,
    }
    (out_dir / "exp41_learning_curve_12-02-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--output-dir", type=Path, default=EXP_DIR / "results")
    args = ap.parse_args()
    res = run_all(args.output_dir)
    print("Overall verdict:", res["hypotheses"]["overall_verdict"])
    print("Hypotheses:", json.dumps(res["hypotheses"], indent=2))


if __name__ == "__main__":
    main()
