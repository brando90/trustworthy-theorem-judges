#!/usr/bin/env python3
"""Experiment 35 (N1): Between-cohort versus within-cohort decomposition of pooled correlation.

Diagnostic analysis on DEV_HISTORY_445 (50 tasks, 175 artifacts, 445 ratings) and the
20-task exp27_split test subset (250-rating and 11-30 254-rating snapshots).
CPU only ("no model, python on skampere1"), $0, no new model calls, no DT, not Lean-checked.
"""
from __future__ import annotations

import csv
import hashlib
import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy import stats

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

EXP27_DIR = ROOT / "experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026"
EXP28_DIR = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import F8_FEATURES, Ordinal, ce, marginal, rps, smooth, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)

PINNED_SHA256 = {
    "artifacts_445": (
        EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv",
        "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    ),
    "h2_scores_445": (
        EXP28_DIR / "data_11-26-2026/judge_scores_h2_11-26-2026.csv",
        "1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3",
    ),
    "candidate_fsc_v1": (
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
    "rescore_1130_old": (
        EXP27_DIR / "data_11-30-2026/human_ratings_old_11-24-2026.csv",
        "7960c1bef3c08406dc4f48d79727dbf73c4813e28edc5f3331bd28b0277fde00",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_pins() -> dict[str, str]:
    verified = {}
    for key, (path, expected) in PINNED_SHA256.items():
        actual = sha256_file(path)
        if actual != expected:
            raise RuntimeError(f"SHA-256 mismatch for {key} ({path}): expected {expected}, got {actual}")
        verified[key] = actual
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
    if len(x) < 2:
        return float("nan")
    if float(x.max() - x.min()) <= 1e-12 or float(y.max() - y.min()) <= 1e-12:
        return float("nan")
    return pearson_safe(_ranks_tie_avg(x), _ranks_tie_avg(y))


def within_set_rank_spearman(x: np.ndarray, y: np.ndarray, sets: np.ndarray) -> float:
    xr, yr = [], []
    for s in ("old", "new"):
        m = np.where(sets == s)[0]
        if len(m) < 2 or float(x[m].max() - x[m].min()) <= 1e-12 or float(y[m].max() - y[m].min()) <= 1e-12:
            return float("nan")
        xr.append(_ranks_tie_avg(x[m]) / len(m))
        yr.append(_ranks_tie_avg(y[m]) / len(m))
    return pearson_safe(np.concatenate(xr), np.concatenate(yr))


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


def pearson_covariance_decomposition(x: np.ndarray, y: np.ndarray, sets: np.ndarray) -> dict[str, float]:
    """Exact law-of-total-covariance decomposition across cohorts g in {'old', 'new'}.

    Cov_total(X, Y) = Cov_between(X, Y) + Cov_within(X, Y), so
    r_pool = r_between_contrib + r_within_contrib exactly.
    """
    nan_dict = {
        k: float("nan")
        for k in ("r_pool", "r_between_contrib", "r_within_contrib", "between_cov_share", "identity_abs_err")
    }
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    n = len(x)
    if n < 2:
        return nan_dict
    mx, my = x.mean(), y.mean()
    vx = np.mean((x - mx) ** 2)
    vy = np.mean((y - my) ** 2)
    if vx <= 1e-24 or vy <= 1e-24:
        return nan_dict
    cov_tot = float(np.mean((x - mx) * (y - my)))
    cov_bet = 0.0
    cov_win = 0.0
    for s in ("old", "new"):
        m = sets == s
        if not np.any(m):
            return nan_dict
        w = float(np.mean(m))
        mxs, mys = float(x[m].mean()), float(y[m].mean())
        cov_bet += w * (mxs - mx) * (mys - my)
        cov_win += w * float(np.mean((x[m] - mxs) * (y[m] - mys)))
    denom = float(np.sqrt(vx * vy))
    r_pool = cov_tot / denom
    r_bet = cov_bet / denom
    r_win = cov_win / denom
    share = cov_bet / cov_tot if abs(cov_tot) > 1e-15 else float("nan")
    return {
        "r_pool": r_pool,
        "r_between_contrib": r_bet,
        "r_within_contrib": r_win,
        "between_cov_share": share,
        "identity_abs_err": abs((r_bet + r_win) - r_pool),
    }


def load_panel() -> dict:
    rows = list(csv.DictReader(PINNED_SHA256["artifacts_445"][0].open(newline="")))
    if len(rows) != 175:
        raise RuntimeError(f"Expected 175 rows, got {len(rows)}")
    n = len(rows)
    items = np.array([r["item"] for r in rows])
    tasks = np.array([r["task"] for r in rows])
    sets = np.array([r["set"] for r in rows])
    splits = np.array([r["split"] for r in rows])
    folds = np.array([int(r["cv5_fold"]) for r in rows])
    C = np.zeros((n, 6), dtype=np.float64)
    P = np.zeros((n, 6), dtype=np.float64)
    total_ratings = 0
    for i, r in enumerate(rows):
        rats = [int(x) for x in r["ratings_all"].split()]
        C[i] = np.bincount(rats, minlength=6)
        P[i] = C[i] / C[i].sum()
        total_ratings += len(rats)
    if total_ratings != 445:
        raise RuntimeError(f"Expected 445 ratings, got {total_ratings}")

    D = {
        "item": items,
        "task": tasks,
        "set": sets,
        "split": splits,
        "cv5_fold": folds,
        "C": C,
        "P": P,
        "n": n,
        "total_ratings": total_ratings,
    }
    for col in ("astra", "opus", "h3_score", "h3_expected"):
        D[col] = np.array([float(r[col]) for r in rows], dtype=np.float64)

    # Raw H2 histograms (3 calls each for H2_astra and H2_opus; 6 calls combined)
    h2_by_judge: dict[str, dict[str, list[int]]] = {"H2_astra": {}, "H2_opus": {}}
    for r in csv.DictReader(PINNED_SHA256["h2_scores_445"][0].open(newline="")):
        j = r["judge"]
        if j in h2_by_judge:
            h2_by_judge[j].setdefault(r["item"], []).append(int(r["score_0to5"]))

    forecasts_50: dict[str, np.ndarray] = {}
    # Fold-wise global pooled constant
    q_pool_const = np.zeros((n, 6), dtype=np.float64)
    for f in range(5):
        te = np.where(folds == f)[0]
        tr = np.where(folds != f)[0]
        q_pool_const[te] = marginal(C[tr])
    forecasts_50["foldwise_pooled_constant"] = q_pool_const

    # Load Phase 0 OOF forecasts (constant_set, FG8_3fam_struct, FG8_3fam_struct_plus_thm_ratio, h4_struct)
    by_model: dict[str, dict[str, np.ndarray]] = {}
    for r in csv.DictReader(PINNED_SHA256["phase0_oof_forecasts"][0].open(newline="")):
        by_model.setdefault(r["model"], {})[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)], dtype=np.float64)
    for mname, label in (
        ("constant_set", "foldwise_set_aware_constant"),
        ("candidate_fsc_v1", "candidate_fsc_v1_phase0_copy"),
        ("FG8_3fam_struct", "FG8_3fam_struct"),
        ("FG8_3fam_struct_plus_thm_ratio", "FG8_3fam_struct_plus_thm_ratio"),
        ("h4_struct", "h4_struct"),
    ):
        if mname in by_model:
            forecasts_50[label] = np.stack([by_model[mname][it] for it in items])

    # Load canonical candidate-fsc-v1 directly from Exp 29
    cand_map = {}
    for r in csv.DictReader(PINNED_SHA256["candidate_fsc_v1"][0].open(newline="")):
        cand_map[r["item"]] = np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64)
    forecasts_50["candidate-fsc-v1"] = np.stack([cand_map[it] for it in items])
    if "candidate_fsc_v1_phase0_copy" in forecasts_50:
        max_diff = float(np.max(np.abs(forecasts_50["candidate-fsc-v1"] - forecasts_50.pop("candidate_fsc_v1_phase0_copy"))))
        if max_diff > 1e-12:
            raise RuntimeError(f"candidate-fsc-v1 mismatch vs Phase 0 copy: {max_diff}")

    # Add raw H2_astra, H2_opus, and H2_astra_opus (smoothed once at eps=1e-6)
    for j in ("H2_astra", "H2_opus"):
        q_raw = np.zeros((n, 6), dtype=np.float64)
        for i, it in enumerate(items):
            sc = h2_by_judge[j][it]
            if len(sc) != 3:
                raise RuntimeError(f"Expected 3 repeats for {j} on {it}, got {len(sc)}")
            q_raw[i] = smooth(np.bincount(sc, minlength=6) / 3.0)
        forecasts_50[j] = q_raw

    q_h2_6 = np.zeros((n, 6), dtype=np.float64)
    for i, it in enumerate(items):
        sc = h2_by_judge["H2_astra"][it] + h2_by_judge["H2_opus"][it]
        q_h2_6[i] = smooth(np.bincount(sc, minlength=6) / 6.0)
    forecasts_50["H2_astra_opus_raw6"] = q_h2_6

    D["forecasts_50"] = forecasts_50

    # Also load 11-30-2026 254-rating snapshot for the 20-task exp27_split sensitivity
    r1130_map = {}
    for fn_key in ("rescore_1130_old", "rescore_1130_new"):
        for r in csv.DictReader(PINNED_SHA256[fn_key][0].open(newline="")):
            rats = [int(x) for x in r["ratings_sorted_0to5_rater_identity_removed"].split()]
            r1130_map[r["item"]] = rats
    C_1130 = np.zeros((n, 6), dtype=np.float64)
    P_1130 = np.zeros((n, 6), dtype=np.float64)
    tot_1130 = 0
    for i, it in enumerate(items):
        rats = r1130_map[it]
        C_1130[i] = np.bincount(rats, minlength=6)
        P_1130[i] = C_1130[i] / C_1130[i].sum()
        tot_1130 += len(rats)
    if tot_1130 != 449:
        raise RuntimeError(f"Expected 195+254=449 ratings in 11-30 snapshot, got {tot_1130}")
    D["C_1130"] = C_1130
    D["P_1130"] = P_1130
    return D


def evaluate_forecast_panel(
    tasks: np.ndarray,
    sets: np.ndarray,
    P: np.ndarray,
    forecasts: dict[str, np.ndarray],
    baseline_key: str,
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict:
    """Compute RPS, CE, TVD, paired diffs vs baseline_key, and between/within correlation decomposition."""
    ut = np.array(sorted(set(tasks.tolist())))
    groups = [np.where(tasks == t)[0] for t in ut]
    n_tasks = len(ut)
    rng = np.random.default_rng(seed)

    # Pre-draw bootstrap index arrays once so all models and paired differences share identical draws
    boot_indices = [np.concatenate([groups[i] for i in rng.integers(0, n_tasks, n_tasks)]) for _ in range(draws)]

    y_full = P @ SCORES
    i_new_full = (sets == "new").astype(np.float64)
    Q_base = forecasts[baseline_key]
    rps_base = rps(P, Q_base)
    ce_base = ce(P, Q_base)
    tvd_base = tvd(P, Q_base)

    # Set-only binary indicator Spearman/Pearson on pooled
    rho_set_point = spearman_safe(i_new_full, y_full)
    r_set_point = pearson_safe(i_new_full, y_full)
    rho_set_draws = np.array([spearman_safe(i_new_full[ix], y_full[ix]) for ix in boot_indices])
    r_set_draws = np.array([pearson_safe(i_new_full[ix], y_full[ix]) for ix in boot_indices])

    def ci_and_nan(arr: np.ndarray) -> tuple[list[float | None], int]:
        fin = arr[np.isfinite(arr)]
        n_nan = int(len(arr) - len(fin))
        if len(fin) == 0:
            return [None, None], n_nan
        return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))], n_nan

    out_models = {}
    for name, Q in forecasts.items():
        r_vec = rps(P, Q)
        c_vec = ce(P, Q)
        t_vec = tvd(P, Q)
        dr_vec = r_vec - rps_base
        dc_vec = c_vec - ce_base
        dt_vec = t_vec - tvd_base
        x_full = Q @ SCORES

        m_res: dict[str, dict] = {}
        for sub in ("pooled", "old", "new"):
            sub_mask = np.ones(len(tasks), dtype=bool) if sub == "pooled" else (sets == sub)
            sub_idx = np.where(sub_mask)[0]
            sub_tasks = np.array(sorted(set(tasks[sub_idx].tolist())))
            if sub == "pooled":
                sub_boot = boot_indices
            else:
                # Independent task-cluster bootstrap on the 25/10 tasks of that cohort with the same fixed seed
                sub_groups = [np.where((tasks == t) & sub_mask)[0] for t in sub_tasks]
                sub_rng = np.random.default_rng(seed)
                sub_boot = [
                    np.concatenate([sub_groups[i] for i in sub_rng.integers(0, len(sub_tasks), len(sub_tasks))])
                    for _ in range(draws)
                ]

            x_s, y_s = x_full[sub_idx], y_full[sub_idx]
            pt = {
                "n_tasks": int(len(sub_tasks)),
                "n_artifacts": int(len(sub_idx)),
                "RPS": float(r_vec[sub_idx].mean()),
                "CE": float(c_vec[sub_idx].mean()),
                "TVD": float(t_vec[sub_idx].mean()),
                "dRPS_vs_set_constant": float(dr_vec[sub_idx].mean()),
                "dCE_vs_set_constant": float(dc_vec[sub_idx].mean()),
                "dTVD_vs_set_constant": float(dt_vec[sub_idx].mean()),
                "bias_judge_minus_human": float(x_s.mean() - y_s.mean()),
                "mean_judge": float(x_s.mean()),
                "mean_human": float(y_s.mean()),
                "ICC_A1": icc_a1(x_s, y_s),
                "Spearman": spearman_safe(x_s, y_s),
                "Pearson": pearson_safe(x_s, y_s),
            }

            b_rps = np.array([float(r_vec[ix].mean()) for ix in sub_boot])
            b_ce = np.array([float(c_vec[ix].mean()) for ix in sub_boot])
            b_tvd = np.array([float(t_vec[ix].mean()) for ix in sub_boot])
            b_drps = np.array([float(dr_vec[ix].mean()) for ix in sub_boot])
            b_dce = np.array([float(dc_vec[ix].mean()) for ix in sub_boot])
            b_dtvd = np.array([float(dt_vec[ix].mean()) for ix in sub_boot])
            b_bias = np.array([float(x_full[ix].mean() - y_full[ix].mean()) for ix in sub_boot])
            b_sp = np.array([spearman_safe(x_full[ix], y_full[ix]) for ix in sub_boot])
            b_pe = np.array([pearson_safe(x_full[ix], y_full[ix]) for ix in sub_boot])

            sp_ci, sp_nan = ci_and_nan(b_sp)
            pe_ci, pe_nan = ci_and_nan(b_pe)
            drps_ci, _ = ci_and_nan(b_drps)
            dce_ci, _ = ci_and_nan(b_dce)
            dtvd_ci, _ = ci_and_nan(b_dtvd)

            entry = {
                **pt,
                "RPS_ci95": ci_and_nan(b_rps)[0],
                "CE_ci95": ci_and_nan(b_ce)[0],
                "TVD_ci95": ci_and_nan(b_tvd)[0],
                "dRPS_ci95": drps_ci,
                "dRPS_p_ge0": float((1 + np.sum(b_drps >= 0.0)) / (draws + 1)),
                "dCE_ci95": dce_ci,
                "dTVD_ci95": dtvd_ci,
                "bias_ci95": ci_and_nan(b_bias)[0],
                "Spearman_ci95": sp_ci,
                "Spearman_nan_draws": sp_nan,
                "Pearson_ci95": pe_ci,
                "Pearson_nan_draws": pe_nan,
                "beats_set_constant": bool(
                    name != baseline_key
                    and drps_ci[1] is not None
                    and drps_ci[1] < 0.0
                    and pt["dCE_vs_set_constant"] <= 0.0
                    and pt["dTVD_vs_set_constant"] <= 0.0
                ),
            }

            if sub == "pooled":
                w_sp_pt = within_set_rank_spearman(x_full, y_full, sets)
                b_wsp = np.array([within_set_rank_spearman(x_full[ix], y_full[ix], sets[ix]) for ix in sub_boot])
                wsp_ci, wsp_nan = ci_and_nan(b_wsp)

                dec_pt = pearson_covariance_decomposition(x_full, y_full, sets)
                b_dec = [pearson_covariance_decomposition(x_full[ix], y_full[ix], sets[ix]) for ix in sub_boot]
                b_rbet = np.array([d["r_between_contrib"] for d in b_dec])
                b_rwin = np.array([d["r_within_contrib"] for d in b_dec])
                b_sh = np.array([d["between_cov_share"] for d in b_dec])

                ratio_pt = (
                    float(rho_set_point / pt["Spearman"])
                    if np.isfinite(pt["Spearman"]) and abs(pt["Spearman"]) > 1e-12
                    else float("nan")
                )
                b_ratio = np.where(
                    np.isfinite(b_sp) & (np.abs(b_sp) > 1e-12),
                    rho_set_draws / b_sp,
                    np.nan,
                )
                ratio_ci, ratio_nan = ci_and_nan(b_ratio)

                entry["decomposition"] = {
                    "within_rank_Spearman": w_sp_pt,
                    "within_rank_Spearman_ci95": wsp_ci,
                    "within_rank_Spearman_nan_draws": wsp_nan,
                    "set_binary_Spearman": rho_set_point,
                    "set_binary_Ratio_to_pooled_Spearman": ratio_pt,
                    "set_binary_Ratio_ci95": ratio_ci,
                    "set_binary_Ratio_nan_draws": ratio_nan,
                    "r_between_contrib": dec_pt["r_between_contrib"],
                    "r_between_contrib_ci95": ci_and_nan(b_rbet)[0],
                    "r_within_contrib": dec_pt["r_within_contrib"],
                    "r_within_contrib_ci95": ci_and_nan(b_rwin)[0],
                    "between_cov_share": dec_pt["between_cov_share"],
                    "between_cov_share_ci95": ci_and_nan(b_sh)[0],
                    "identity_abs_err": dec_pt["identity_abs_err"],
                }
            m_res[sub] = entry
        out_models[name] = m_res

    return {
        "set_binary_indicator": {
            "Spearman": rho_set_point,
            "Spearman_ci95": ci_and_nan(rho_set_draws)[0],
            "Pearson": r_set_point,
            "Pearson_ci95": ci_and_nan(r_set_draws)[0],
        },
        "models": out_models,
    }


def make_figure(res50: dict, res20_250: dict, out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(11.5, 4.6), dpi=180)

    # Panel A: Pearson covariance decomposition (between vs within contribution)
    ax = axes[0]
    models_a = [
        ("foldwise_set_aware_constant", "Set Const (50t)"),
        ("H2_astra", "H2 Astra (50t)"),
        ("H2_opus", "H2 Opus (50t)"),
        ("h4_struct", "h4_struct (50t)"),
        ("FG8_3fam_struct", "FG8 (50t)"),
        ("candidate-fsc-v1", "cand-fsc-v1 (50t)"),
        ("FG8_3fam_struct_plus_thm_ratio", "FG8+thm (50t)"),
    ]
    y_pos = np.arange(len(models_a))
    r_bet = [res50["models"][k]["pooled"]["decomposition"]["r_between_contrib"] for k, _ in models_a]
    r_win = [res50["models"][k]["pooled"]["decomposition"]["r_within_contrib"] for k, _ in models_a]
    ax.barh(y_pos, r_bet, color="#d95f02", alpha=0.88, label="Between-cohort contribution")
    ax.barh(y_pos, r_win, left=r_bet, color="#1b9e77", alpha=0.88, label="Within-cohort contribution")
    ax.set_yticks(y_pos)
    ax.set_yticklabels([lbl for _, lbl in models_a], fontsize=8.5)
    ax.set_xlabel("Additive contribution to pooled Pearson r")
    ax.set_title("A. Exact Decomposition of Pooled Pearson r (50 tasks)")
    ax.set_xlim(0.0, 1.0)
    ax.grid(True, linestyle="--", alpha=0.5)
    ax.legend(loc="lower right", fontsize=8)

    # Panel B: Pooled Spearman vs Within-set Spearman vs Set-Only line
    ax2 = axes[1]
    entries_b = [
        ("50t cand-fsc-v1", res50["models"]["candidate-fsc-v1"]),
        ("50t FG8", res50["models"]["FG8_3fam_struct"]),
        ("50t H2 Opus", res50["models"]["H2_opus"]),
        ("50t H2 Astra", res50["models"]["H2_astra"]),
        ("20t F8 (test)", res20_250["models"]["F8"]),
    ]
    xb = np.arange(len(entries_b))
    w = 0.25
    sp_pool = [e["pooled"]["Spearman"] for _, e in entries_b]
    sp_old = [e["old"]["Spearman"] for _, e in entries_b]
    sp_new = [e["new"]["Spearman"] for _, e in entries_b]
    ax2.bar(xb - w, sp_pool, width=w, color="#7570b3", label="Pooled Spearman")
    ax2.bar(xb, sp_old, width=w, color="#e7298a", label="Old-only Spearman")
    ax2.bar(xb + w, sp_new, width=w, color="#66a61e", label="New-only Spearman")
    ax2.axhline(
        res50["set_binary_indicator"]["Spearman"],
        color="#d95f02",
        linestyle=":",
        linewidth=1.6,
        label=f"50t Binary Set-Only ({res50['set_binary_indicator']['Spearman']:.3f})",
    )
    ax2.set_xticks(xb)
    ax2.set_xticklabels([lbl for lbl, _ in entries_b], rotation=18, ha="right", fontsize=8.5)
    ax2.set_ylabel("Spearman rank correlation")
    ax2.set_title("B. Pooled vs Within-Cohort Spearman (Diagnostic)")
    ax2.set_ylim(0.0, 1.05)
    ax2.grid(True, linestyle="--", alpha=0.5)
    ax2.legend(loc="lower right", fontsize=7.8)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all() -> dict:
    verified_hashes = verify_pins()
    D = load_panel()

    # 1. 50-task DEV_HISTORY_445 analysis
    res50 = evaluate_forecast_panel(
        tasks=D["task"],
        sets=D["set"],
        P=D["P"],
        forecasts=D["forecasts_50"],
        baseline_key="foldwise_set_aware_constant",
        draws=DRAWS,
        seed=SEED,
    )

    # Sanity alignment against published Exp 29 / Exp 34 numbers
    cand_rps = res50["models"]["candidate-fsc-v1"]["pooled"]["RPS"]
    const_rps = res50["models"]["foldwise_set_aware_constant"]["pooled"]["RPS"]
    if abs(cand_rps - 0.068432) > 1e-4 or abs(const_rps - 0.118638) > 1e-4:
        raise RuntimeError(f"Alignment failure: cand={cand_rps}, const={const_rps}")

    # 2. 20-task exp27_split held-out test (both 250-rating DEV_HISTORY_445 and 11-30 254-rating sync)
    fit_idx = np.where(D["split"] != "test")[0]
    te_idx = np.where(D["split"] == "test")[0]
    if set(D["task"][fit_idx]).intersection(set(D["task"][te_idx])):
        raise RuntimeError("Task leakage between train+val and test!")

    f8_head = Ordinal(F8_FEATURES, alpha=0.0, m=0.0, objective="ce", const_mode="pooled").fit(D, fit_idx)
    q_f8_te = f8_head.predict(D, te_idx, temperature=1.0)
    per_set_const = {
        s: marginal(D["C"][fit_idx][D["set"][fit_idx] == s]) for s in ("old", "new")
    }
    q_set_const_te = np.stack([per_set_const[s] for s in D["set"][te_idx]])
    q_pool_const_te = np.repeat(marginal(D["C"][fit_idx])[None, :], len(te_idx), axis=0)

    forecasts_20 = {
        "exp27_set_aware_constant": q_set_const_te,
        "exp27_pooled_constant": q_pool_const_te,
        "F8": q_f8_te,
        "H2_astra_opus_raw6": D["forecasts_50"]["H2_astra_opus_raw6"][te_idx],
        "H2_astra": D["forecasts_50"]["H2_astra"][te_idx],
        "H2_opus": D["forecasts_50"]["H2_opus"][te_idx],
    }

    res20_250 = evaluate_forecast_panel(
        tasks=D["task"][te_idx],
        sets=D["set"][te_idx],
        P=D["P"][te_idx],
        forecasts=forecasts_20,
        baseline_key="exp27_set_aware_constant",
        draws=DRAWS,
        seed=SEED,
    )
    if abs(res20_250["models"]["F8"]["pooled"]["RPS"] - 0.0737) > 5e-4:
        raise RuntimeError(f"F8 test RPS alignment mismatch: {res20_250['models']['F8']['pooled']['RPS']}")

    res20_254 = evaluate_forecast_panel(
        tasks=D["task"][te_idx],
        sets=D["set"][te_idx],
        P=D["P_1130"][te_idx],
        forecasts=forecasts_20,
        baseline_key="exp27_set_aware_constant",
        draws=DRAWS,
        seed=SEED,
    )

    # Adjudicate pre-registered hypotheses H1, H2, H3
    r_rho_cand_50 = res50["models"]["candidate-fsc-v1"]["pooled"]["decomposition"]["set_binary_Ratio_to_pooled_Spearman"]
    r_rho_f8_20 = res20_250["models"]["F8"]["pooled"]["decomposition"]["set_binary_Ratio_to_pooled_Spearman"]
    h1_cand_50 = bool(r_rho_cand_50 >= 0.85)
    h1_f8_20 = bool(r_rho_f8_20 >= 0.85)
    h1_pass = bool(h1_cand_50 and h1_f8_20)

    cand_old_ci = res50["models"]["candidate-fsc-v1"]["old"]["Spearman_ci95"]
    cand_new_ci = res50["models"]["candidate-fsc-v1"]["new"]["Spearman_ci95"]
    h2_old = bool(cand_old_ci[0] is not None and cand_old_ci[0] > 0.0)
    h2_new = bool(cand_new_ci[0] is not None and cand_new_ci[0] > 0.0)
    h2_pass = bool(h2_old and h2_new)

    judge_list_6 = [
        "FG8_3fam_struct_plus_thm_ratio",
        "candidate-fsc-v1",
        "FG8_3fam_struct",
        "h4_struct",
        "H2_opus",
        "H2_astra",
    ]
    order_rps = sorted(judge_list_6, key=lambda m: res50["models"][m]["pooled"]["RPS"])
    order_drps = sorted(judge_list_6, key=lambda m: res50["models"][m]["pooled"]["dRPS_vs_set_constant"])
    order_spearman = sorted(judge_list_6, key=lambda m: -res50["models"][m]["pooled"]["Spearman"])
    disagreements = []
    for i in range(len(judge_list_6)):
        for j in range(i + 1, len(judge_list_6)):
            a, b = judge_list_6[i], judge_list_6[j]
            rps_diff = res50["models"][a]["pooled"]["RPS"] - res50["models"][b]["pooled"]["RPS"]
            sp_diff = res50["models"][a]["pooled"]["Spearman"] - res50["models"][b]["pooled"]["Spearman"]
            # Better RPS means rps_diff < 0; better Spearman means sp_diff > 0. Disagreement when both < 0 or both > 0.
            if (rps_diff < 0 and sp_diff < 0) or (rps_diff > 0 and sp_diff > 0):
                disagreements.append({"judge_a": a, "judge_b": b, "rps_a_minus_b": rps_diff, "spearman_a_minus_b": sp_diff})
    h3_pass = bool((order_rps == order_drps) and len(disagreements) >= 1)

    overall_verdict = "PASS (diagnostic)" if (h1_pass and h2_pass) else "FAIL (diagnostic)"

    out_dir = EXP_DIR / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    fig_path = out_dir / "fig_n1_between_vs_within.png"
    make_figure(res50, res20_250, fig_path)

    # Write flat CSV summary (RPS, CE, TVD first; Spearman, Pearson secondary)
    csv_path = out_dir / "n1_summary_table_12-01-2026.csv"
    with csv_path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow([
            "panel", "model", "stratum", "n_tasks", "n_artifacts",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_set_const", "dRPS_lo", "dRPS_hi",
            "bias_J_minus_H", "ICC_A1",
            "Spearman", "Spearman_lo", "Spearman_hi",
            "Pearson", "Pearson_lo", "Pearson_hi",
            "set_binary_Spearman_ratio", "between_Pearson_cov_share",
        ])
        for pname, pdict in (("50task_445", res50), ("20task_test_250", res20_250), ("20task_test_254", res20_254)):
            for mname, mdict in pdict["models"].items():
                for sub in ("pooled", "old", "new"):
                    e = mdict[sub]
                    dec = e.get("decomposition", {})
                    w.writerow([
                        pname, mname, sub, e["n_tasks"], e["n_artifacts"],
                        f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                        f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                        f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                        f"{e['dRPS_vs_set_constant']:.6f}", f"{e['dRPS_ci95'][0]:.6f}", f"{e['dRPS_ci95'][1]:.6f}",
                        f"{e['bias_judge_minus_human']:.6f}", f"{e['ICC_A1']:.6f}",
                        f"{e['Spearman']:.6f}" if np.isfinite(e["Spearman"]) else "nan",
                        f"{e['Spearman_ci95'][0]:.6f}" if e["Spearman_ci95"][0] is not None else "nan",
                        f"{e['Spearman_ci95'][1]:.6f}" if e["Spearman_ci95"][1] is not None else "nan",
                        f"{e['Pearson']:.6f}" if np.isfinite(e["Pearson"]) else "nan",
                        f"{e['Pearson_ci95'][0]:.6f}" if e["Pearson_ci95"][0] is not None else "nan",
                        f"{e['Pearson_ci95'][1]:.6f}" if e["Pearson_ci95"][1] is not None else "nan",
                        f"{dec['set_binary_Ratio_to_pooled_Spearman']:.6f}" if "set_binary_Ratio_to_pooled_Spearman" in dec and np.isfinite(dec["set_binary_Ratio_to_pooled_Spearman"]) else "",
                        f"{dec['between_cov_share']:.6f}" if "between_cov_share" in dec and np.isfinite(dec["between_cov_share"]) else "",
                    ])

    payload = {
        "experiment": "35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026",
        "date": "12-01-2026",
        "status": "diagnostic, not confirmation",
        "harness_and_model": "no model, python on skampere1 (cached frontier judge forecasts from Exps 25, 27, 28, 29, 34)",
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "completeness_gate": {
            "n_50task_artifacts_expected": 175,
            "n_50task_artifacts_scored": 175,
            "n_50task_ratings": 445,
            "n_20task_test_artifacts_expected": 70,
            "n_20task_test_artifacts_scored": 70,
            "n_20task_test_ratings_1126": int(D["C"][te_idx].sum()),
            "n_20task_test_ratings_1130": int(D["C_1130"][te_idx].sum()),
            "failed_or_skipped_cells": 0,
            "all_pins_verified": True,
        },
        "pinned_sha256": verified_hashes,
        "hypotheses": {
            "H1_set_only_reproduces_ge_85pct_pooled_Spearman": {
                "pass": h1_pass,
                "candidate_fsc_v1_50task_ratio": r_rho_cand_50,
                "candidate_fsc_v1_50task_ge_085": h1_cand_50,
                "F8_20task_test_ratio": r_rho_f8_20,
                "F8_20task_test_ge_085": h1_f8_20,
            },
            "H2_candidate_within_cohort_Spearman_ci_gt_0": {
                "pass": h2_pass,
                "old_Spearman": res50["models"]["candidate-fsc-v1"]["old"]["Spearman"],
                "old_ci95": cand_old_ci,
                "old_gt_0": h2_old,
                "new_Spearman": res50["models"]["candidate-fsc-v1"]["new"]["Spearman"],
                "new_ci95": cand_new_ci,
                "new_gt_0": h2_new,
            },
            "H3_rps_order_matches_drps_and_disagrees_with_Spearman": {
                "pass": h3_pass,
                "order_by_RPS": order_rps,
                "order_by_dRPS": order_drps,
                "order_by_Spearman": order_spearman,
                "rps_vs_spearman_disagreements": disagreements,
            },
            "overall_verdict": overall_verdict,
        },
        "panel_50task_445": res50,
        "panel_20task_test_250": res20_250,
        "panel_20task_test_254": res20_254,
    }
    json_path = out_dir / "n1_decomposition_12-01-2026.json"
    json_path.write_text(json.dumps(payload, indent=2) + "\n")
    return payload


if __name__ == "__main__":
    res = run_all()
    print("Verdict:", res["hypotheses"]["overall_verdict"])
    print("H1:", json.dumps(res["hypotheses"]["H1_set_only_reproduces_ge_85pct_pooled_Spearman"], indent=2))
    print("H2:", json.dumps(res["hypotheses"]["H2_candidate_within_cohort_Spearman_ci_gt_0"], indent=2))
    print("H3 disagreements:", len(res["hypotheses"]["H3_rps_order_matches_drps_and_disagrees_with_Spearman"]["rps_vs_spearman_disagreements"]))
