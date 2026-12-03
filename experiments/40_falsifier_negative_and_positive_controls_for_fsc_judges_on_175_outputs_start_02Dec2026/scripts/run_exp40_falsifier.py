#!/usr/bin/env python3
"""Experiment 40: Negative and positive controls (falsifier) for candidate-fsc-v1 and FG8_3fam_struct.

Evaluates candidate-fsc-v1, FG8_3fam_struct, and an out-of-fold human-mean positive-control
oracle (PC1_oof_ordinal_human_mean) on DEV_HISTORY_445 (50 tasks, 175 artifacts, 445 ratings)
against foldwise_set_aware_constant under:
  - NC1_within_task_forecast_shuffle: shuffled forecasts within each task
  - NC2_permuted_rater_labels: permuted individual rater scores across rating slots within cohort
    (plus NC2b_within_rater_id_shuffle_new preserving each Exp 09 rater ID's item mask on new-100)
  - NC3_shuffled_labels_across_tasks: shuffled artifact label histograms across items within cohort
    (plus NC3b_task_block_shuffle_within_cohort permuting whole task blocks within cohort)

CPU only ("no model, python on skampere1"), $0.00 spend, 0 model calls, no DT, not Lean-checked proofs.
Diagnostic, not confirmation.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

EXP09_RATINGS = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import Ordinal, ce, marginal, rps, smooth, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)
VALID_SCORES = {"0", "1", "2", "3", "4", "5"}

PINNED_COMBINED_EXP09_SHA256 = "39fcdfd760764797657cb8c7fe8d5881c3dc27084ea7601e212e9f32fe1f9e6c"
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
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compute_exp09_combined_digest() -> tuple[str, list[Path]]:
    files = sorted(EXP09_RATINGS.glob("*__native_main_*.csv"))
    h = hashlib.sha256()
    for p in files:
        suffix = p.name.split("__", 1)[1]
        h.update(suffix.encode() + b"\0" + sha256_file(p).encode() + b"\n")
    return h.hexdigest(), files


def verify_pins() -> dict[str, str]:
    verified = {}
    comb, files = compute_exp09_combined_digest()
    if len(files) != 33 or comb != PINNED_COMBINED_EXP09_SHA256:
        raise RuntimeError(
            f"Exp 09 manifest SHA-256 mismatch: expected {PINNED_COMBINED_EXP09_SHA256}, got {comb} ({len(files)} files)"
        )
    verified["exp09_33_native_main_combined"] = comb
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


def privacy_scan_dir(out_dir: Path, banned_phrases: set[str]) -> None:
    for p in out_dir.rglob("*"):
        if not p.is_file() or p.suffix.lower() in {".png", ".pdf", ".pyc"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for bp in banned_phrases:
            if len(bp) >= 4 and bp.lower() in txt.lower():
                raise RuntimeError(f"Privacy violation in {p}: matched banned rater string")
        item_tag = "native-heavy-11-11-2026" + "__item"
        for line in txt.splitlines():
            if item_tag in line and re.search(r"\b(T\d{2}|V\d{2}|A1)\b", line):
                raise RuntimeError(f"Rater-by-item row violation in {p}")


def compute_foldwise_set_constant_batch(C_batch: np.ndarray, folds: np.ndarray, sets: np.ndarray) -> np.ndarray:
    """Compute fold-wise set-aware constant for a batch of count matrices C_batch of shape (B, N, 6)."""
    B, N, _ = C_batch.shape
    Q_const = np.zeros((B, N, 6), dtype=np.float64)
    unique_folds = sorted(set(folds.tolist()))
    for f in unique_folds:
        for s in ("old", "new"):
            te = np.where((folds == f) & (sets == s))[0]
            tr = np.where((folds != f) & (sets == s))[0]
            if len(te) == 0:
                continue
            if len(tr) == 0:
                raise RuntimeError(f"No training items for fold={f}, set={s}")
            c_sum = C_batch[:, tr, :].sum(axis=1)  # (B, 6)
            p_marg = smooth(c_sum / c_sum.sum(axis=-1, keepdims=True))  # (B, 6)
            Q_const[:, te, :] = p_marg[:, None, :]
    return Q_const


def build_oof_human_mean_oracle(D: dict) -> np.ndarray:
    """Positive control: OOF cumulative-logit forecast seeing only each artifact's scalar human mean."""
    n = len(D["P"])
    Q = np.zeros((n, 6), dtype=np.float64)
    D_fit = {
        "C": D["C"],
        "P": D["P"],
        "set": D["set"],
        "human_mean": np.asarray(D["human_mean"], dtype=np.float64),
    }
    for f in sorted(set(D["cv5_fold"].tolist())):
        te = np.where(D["cv5_fold"] == f)[0]
        tr = np.where(D["cv5_fold"] != f)[0]
        model = Ordinal(["human_mean"], alpha=0.0, m=0.0, objective="ce", const_mode="pooled").fit(D_fit, tr)
        Q[te] = model.predict(D_fit, te, temperature=1.0)
    return Q


def summarize_null_draws(
    obs: dict[str, float],
    draws_dict: dict[str, np.ndarray],
) -> dict[str, object]:
    """Summarize null band [2.5%, 97.5%], null mean, p-value, and pass flag for dRPS, dCE, dTVD."""
    B = len(draws_dict["dRPS"])
    out: dict[str, object] = {}
    for metric in ("dRPS", "dCE", "dTVD"):
        arr = draws_dict[metric]
        lo, hi = float(np.percentile(arr, 2.5)), float(np.percentile(arr, 97.5))
        null_mean = float(np.mean(arr))
        null_sd = float(np.std(arr, ddof=1))
        val = float(obs[metric])
        p_le = float((1 + int(np.sum(arr <= val))) / (B + 1))
        out[f"{metric}_obs"] = val
        out[f"{metric}_null_mean"] = null_mean
        out[f"{metric}_null_sd"] = null_sd
        out[f"{metric}_null_ci95"] = [lo, hi]
        out[f"{metric}_obs_minus_null_mean"] = float(val - null_mean)
        out[f"{metric}_p_null_le_obs"] = p_le
    out["pass_rps_95_band"] = bool(out["dRPS_obs"] < out["dRPS_null_ci95"][0] - 1e-12)
    out["pass_ce_95_band"] = bool(out["dCE_obs"] < out["dCE_null_ci95"][0] - 1e-12)
    out["pass_tvd_95_band"] = bool(out["dTVD_obs"] < out["dTVD_null_ci95"][0] - 1e-12)
    return out


def observed_deltas(P: np.ndarray, Q: np.ndarray, Q_const: np.ndarray, mask: np.ndarray) -> dict[str, float]:
    return {
        "dRPS": float((rps(P[mask], Q[mask]) - rps(P[mask], Q_const[mask])).mean()),
        "dCE": float((ce(P[mask], Q[mask]) - ce(P[mask], Q_const[mask])).mean()),
        "dTVD": float((tvd(P[mask], Q[mask]) - tvd(P[mask], Q_const[mask])).mean()),
    }


def run_nc1_within_task_shuffle(
    P: np.ndarray,
    Q: np.ndarray,
    Q_const: np.ndarray,
    tasks: np.ndarray,
    sets: np.ndarray,
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict[str, dict]:
    """NC1: Permute judge forecast rows Q within each task independently."""
    n = len(P)
    # Pairwise cost delta matrices (n, n) for fast exact lookup
    r_mat = rps(P[:, None, :], Q[None, :, :]) - rps(P, Q_const)[:, None]
    c_mat = ce(P[:, None, :], Q[None, :, :]) - ce(P, Q_const)[:, None]
    t_mat = tvd(P[:, None, :], Q[None, :, :]) - tvd(P, Q_const)[:, None]

    rng = np.random.default_rng(seed)
    ut = sorted(set(tasks.tolist()))
    perm_cols = np.empty((draws, n), dtype=int)
    for t in ut:
        ix = np.where(tasks == t)[0]
        k = len(ix)
        # Generate (draws, k) independent permutations via random keys
        order = np.argsort(rng.random((draws, k)), axis=1)
        perm_cols[:, ix] = ix[order]

    row_idx = np.arange(n)[None, :]
    dr_item = r_mat[row_idx, perm_cols]  # (draws, n)
    dc_item = c_mat[row_idx, perm_cols]
    dt_item = t_mat[row_idx, perm_cols]

    res = {}
    for sub in ("pooled", "old", "new"):
        mask = np.ones(n, dtype=bool) if sub == "pooled" else (sets == sub)
        if not np.any(mask):
            continue
        obs = observed_deltas(P, Q, Q_const, mask)
        res[sub] = summarize_null_draws(
            obs,
            {
                "dRPS": dr_item[:, mask].mean(axis=1),
                "dCE": dc_item[:, mask].mean(axis=1),
                "dTVD": dt_item[:, mask].mean(axis=1),
            },
        )
    return res


def _score_permuted_C_batches(
    C_gen_fn,
    P_obs: np.ndarray,
    Q: np.ndarray,
    Q_const_obs: np.ndarray,
    folds: np.ndarray,
    sets: np.ndarray,
    draws: int,
    chunk_size: int = 1000,
    strata: tuple[str, ...] = ("pooled", "old", "new"),
) -> dict[str, dict]:
    n = len(P_obs)
    acc = {sub: {m: np.empty(draws, dtype=np.float64) for m in ("dRPS", "dCE", "dTVD")} for sub in strata}
    pos = 0
    while pos < draws:
        b = min(chunk_size, draws - pos)
        C_b = C_gen_fn(b)  # (b, n, 6)
        P_b = C_b / C_b.sum(axis=-1, keepdims=True)
        Qc_b = compute_foldwise_set_constant_batch(C_b, folds, sets)  # (b, n, 6)
        dr = rps(P_b, Q[None, :, :]) - rps(P_b, Qc_b)  # (b, n)
        dc = ce(P_b, Q[None, :, :]) - ce(P_b, Qc_b)
        dt = tvd(P_b, Q[None, :, :]) - tvd(P_b, Qc_b)
        for sub in strata:
            mask = np.ones(n, dtype=bool) if sub == "pooled" else (sets == sub)
            acc[sub]["dRPS"][pos : pos + b] = dr[:, mask].mean(axis=1)
            acc[sub]["dCE"][pos : pos + b] = dc[:, mask].mean(axis=1)
            acc[sub]["dTVD"][pos : pos + b] = dt[:, mask].mean(axis=1)
        pos += b

    res = {}
    for sub in strata:
        mask = np.ones(n, dtype=bool) if sub == "pooled" else (sets == sub)
        obs = observed_deltas(P_obs, Q, Q_const_obs, mask)
        res[sub] = summarize_null_draws(obs, acc[sub])
    return res


def run_nc2_permuted_rater_labels(
    C: np.ndarray,
    Q: np.ndarray,
    folds: np.ndarray,
    sets: np.ndarray,
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict[str, dict]:
    """NC2: Permute individual integer rater scores across rating slots within each cohort."""
    n = len(C)
    P_obs = C / C.sum(axis=-1, keepdims=True)
    Q_const_obs = compute_foldwise_set_constant_batch(C[None, :, :], folds, sets)[0]
    rng = np.random.default_rng(seed)

    # Expand individual integer ratings and item indices per cohort
    cohort_slots = {}
    for s in ("old", "new"):
        idx_s = np.where(sets == s)[0]
        scores_s = []
        slot_item_s = []
        for i in idx_s:
            for k in range(6):
                cnt = int(round(C[i, k]))
                if cnt > 0:
                    scores_s.extend([k] * cnt)
                    slot_item_s.extend([i] * cnt)
        cohort_slots[s] = (
            np.array(scores_s, dtype=np.int64),
            np.array(slot_item_s, dtype=np.int64),
        )

    def gen_chunk(b: int) -> np.ndarray:
        C_b = np.zeros((b, n, 6), dtype=np.float64)
        for s in ("old", "new"):
            scores_s, slot_item_s = cohort_slots[s]
            if len(scores_s) == 0:
                continue
            m = len(scores_s)
            order = np.argsort(rng.random((b, m)), axis=1)
            perm_scores = scores_s[order]  # (b, m)
            draw_ids = np.repeat(np.arange(b)[:, None], m, axis=1)
            item_ids = np.repeat(slot_item_s[None, :], b, axis=0)
            np.add.at(C_b, (draw_ids, item_ids, perm_scores), 1.0)
        return C_b

    return _score_permuted_C_batches(gen_chunk, P_obs, Q, Q_const_obs, folds, sets, draws)


def run_nc2b_within_rater_id_new(
    C: np.ndarray,
    Q: np.ndarray,
    folds: np.ndarray,
    sets: np.ndarray,
    rater_assignments_new250: dict[str, tuple[np.ndarray, np.ndarray]],
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict[str, dict]:
    """NC2b sensitivity on new-100: permute each Exp 09 rater ID's scores across that rater's own items."""
    n = len(C)
    P_obs = C / C.sum(axis=-1, keepdims=True)
    Q_const_obs = compute_foldwise_set_constant_batch(C[None, :, :], folds, sets)[0]
    rng = np.random.default_rng(seed)
    old_mask = sets == "old"

    def gen_chunk(b: int) -> np.ndarray:
        C_b = np.zeros((b, n, 6), dtype=np.float64)
        C_b[:, old_mask, :] = C[None, old_mask, :]
        for rid in sorted(rater_assignments_new250):
            item_indices, r_scores = rater_assignments_new250[rid]
            m = len(r_scores)
            if m == 1:
                C_b[:, item_indices[0], r_scores[0]] += 1.0
            else:
                order = np.argsort(rng.random((b, m)), axis=1)
                perm_sc = r_scores[order]
                draw_ids = np.repeat(np.arange(b)[:, None], m, axis=1)
                item_ids = np.repeat(item_indices[None, :], b, axis=0)
                np.add.at(C_b, (draw_ids, item_ids, perm_sc), 1.0)
        return C_b

    return _score_permuted_C_batches(gen_chunk, P_obs, Q, Q_const_obs, folds, sets, draws, strata=("new",))


def run_nc3_across_task_shuffle(
    C: np.ndarray,
    Q: np.ndarray,
    tasks: np.ndarray,
    folds: np.ndarray,
    sets: np.ndarray,
    draws: int = DRAWS,
    seed: int = SEED,
    task_block_mode: bool = False,
) -> dict[str, dict]:
    """NC3: Permute artifact label count vectors across items (or task blocks) within each cohort."""
    n = len(C)
    P_obs = C / C.sum(axis=-1, keepdims=True)
    Q_const_obs = compute_foldwise_set_constant_batch(C[None, :, :], folds, sets)[0]
    rng = np.random.default_rng(seed)

    old_idx = np.where(sets == "old")[0]
    new_idx = np.where(sets == "new")[0]

    if task_block_mode:
        old_tasks = sorted(set(tasks[old_idx].tolist()))
        new_tasks = sorted(set(tasks[new_idx].tolist()))
        old_blocks = np.stack([np.where(tasks == t)[0] for t in old_tasks]) if old_tasks else np.zeros((0, 0), dtype=int)
        new_blocks = np.stack([np.where(tasks == t)[0] for t in new_tasks]) if new_tasks else np.zeros((0, 0), dtype=int)

    def gen_chunk(b: int) -> np.ndarray:
        C_b = np.empty((b, n, 6), dtype=np.float64)
        if not task_block_mode:
            for idx_s in (old_idx, new_idx):
                if len(idx_s) == 0:
                    continue
                order = np.argsort(rng.random((b, len(idx_s))), axis=1)
                C_b[:, idx_s, :] = C[idx_s[order]]
        else:
            for blocks in (old_blocks, new_blocks):
                if len(blocks) == 0:
                    continue
                n_t, k = blocks.shape
                order = np.argsort(rng.random((b, n_t)), axis=1)  # (b, n_t)
                target_flat = blocks.reshape(-1)
                source_flat = blocks[order].reshape(b, n_t * k)
                C_b[:, target_flat, :] = C[source_flat]
        return C_b

    return _score_permuted_C_batches(gen_chunk, P_obs, Q, Q_const_obs, folds, sets, draws)


def bootstrap_panel(
    P: np.ndarray,
    Q_const: np.ndarray,
    models: dict[str, np.ndarray],
    tasks: np.ndarray,
    sets: np.ndarray,
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict[str, dict]:
    """10,000-draw task-cluster bootstrap intervals for RPS, CE, TVD, dRPS, dCE, dTVD, Spearman, Pearson."""
    out: dict[str, dict] = {}
    all_models = {"foldwise_set_aware_constant": Q_const, **models}
    y_full = P @ SCORES

    for sub in ("pooled", "old", "new"):
        mask = np.ones(len(P), dtype=bool) if sub == "pooled" else (sets == sub)
        sub_idx = np.where(mask)[0]
        ut = sorted(set(tasks[sub_idx].tolist()))
        groups = [np.where((tasks == t) & mask)[0] for t in ut]
        rng = np.random.default_rng(seed)
        boot_ix = [np.concatenate([groups[i] for i in rng.integers(0, len(ut), len(ut))]) for _ in range(draws)]

        r_base = rps(P, Q_const)
        c_base = ce(P, Q_const)
        t_base = tvd(P, Q_const)

        for mname, Q in all_models.items():
            rv = rps(P, Q)
            cv = ce(P, Q)
            tv = tvd(P, Q)
            drv = rv - r_base
            dcv = cv - c_base
            dtv = tv - t_base
            x_full = Q @ SCORES

            b_rps = np.array([float(rv[ix].mean()) for ix in boot_ix])
            b_ce = np.array([float(cv[ix].mean()) for ix in boot_ix])
            b_tvd = np.array([float(tv[ix].mean()) for ix in boot_ix])
            b_drps = np.array([float(drv[ix].mean()) for ix in boot_ix])
            b_dce = np.array([float(dcv[ix].mean()) for ix in boot_ix])
            b_dtvd = np.array([float(dtv[ix].mean()) for ix in boot_ix])
            b_sp = np.array([spearman_safe(x_full[ix], y_full[ix]) for ix in boot_ix])
            b_pe = np.array([pearson_safe(x_full[ix], y_full[ix]) for ix in boot_ix])

            def ci(arr: np.ndarray) -> list[float | None]:
                fin = arr[np.isfinite(arr)]
                if len(fin) == 0:
                    return [None, None]
                return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))]

            drps_ci = ci(b_drps)
            pt_dce = float(dcv[sub_idx].mean())
            pt_dtvd = float(dtv[sub_idx].mean())
            out.setdefault(mname, {})[sub] = {
                "n_tasks": len(ut),
                "n_artifacts": len(sub_idx),
                "RPS": float(rv[sub_idx].mean()),
                "RPS_ci95": ci(b_rps),
                "CE": float(cv[sub_idx].mean()),
                "CE_ci95": ci(b_ce),
                "TVD": float(tv[sub_idx].mean()),
                "TVD_ci95": ci(b_tvd),
                "dRPS_vs_set_const": float(drv[sub_idx].mean()),
                "dRPS_ci95": drps_ci,
                "dCE_vs_set_const": pt_dce,
                "dCE_ci95": ci(b_dce),
                "dTVD_vs_set_const": pt_dtvd,
                "dTVD_ci95": ci(b_dtvd),
                "bias_judge_minus_human": float(x_full[sub_idx].mean() - y_full[sub_idx].mean()),
                "mean_judge": float(x_full[sub_idx].mean()),
                "mean_human": float(y_full[sub_idx].mean()),
                "Spearman": spearman_safe(x_full[sub_idx], y_full[sub_idx]),
                "Spearman_ci95": ci(b_sp),
                "Pearson": pearson_safe(x_full[sub_idx], y_full[sub_idx]),
                "Pearson_ci95": ci(b_pe),
                "beats_set_constant": bool(
                    mname != "foldwise_set_aware_constant"
                    and drps_ci[1] is not None
                    and drps_ci[1] < 0.0
                    and pt_dce <= 0.0
                    and pt_dtvd <= 0.0
                ),
            }
    return out


def load_all_inputs() -> tuple[dict, dict[str, tuple[np.ndarray, np.ndarray]], set[str]]:
    rows = list(csv.DictReader(PINNED_FILES["artifacts_445"][0].open(newline="")))
    if len(rows) != 175:
        raise RuntimeError(f"Expected 175 artifacts, got {len(rows)}")
    n = len(rows)
    items = np.array([r["item"] for r in rows])
    tasks = np.array([r["task"] for r in rows])
    sets = np.array([r["set"] for r in rows])
    folds = np.array([int(r["cv5_fold"]) for r in rows])
    C = np.zeros((n, 6), dtype=np.float64)
    P = np.zeros((n, 6), dtype=np.float64)
    tot_r = 0
    for i, r in enumerate(rows):
        rats = [int(x) for x in r["ratings_all"].split()]
        C[i] = np.bincount(rats, minlength=6)
        P[i] = C[i] / C[i].sum()
        tot_r += len(rats)
    if tot_r != 445:
        raise RuntimeError(f"Expected 445 ratings, got {tot_r}")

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

    # Verify batch constant matches Phase 0 constant bit-identically
    Q_const_recomp = compute_foldwise_set_constant_batch(C[None, :, :], folds, sets)[0]
    if float(np.max(np.abs(Q_const - Q_const_recomp))) > 1e-12:
        raise RuntimeError("Foldwise set-aware constant mismatch against Phase 0")

    # Load Exp 09 CSVs in memory for NC2b and banned phrases
    item_to_idx = {str(items[i]): i for i in range(n)}
    banned_phrases: set[str] = set()
    by_rater: dict[str, dict[str, int]] = {}
    for path in sorted(EXP09_RATINGS.glob("*__native_main_*.csv")):
        is_owner = path.name.endswith("__native_main_A1.csv")
        if not is_owner:
            stem = path.name.split("__", 1)[0]
            banned_phrases.add(stem)
            banned_phrases.add(stem.replace("_", " "))
        for row in csv.DictReader(path.open(newline="")):
            rname = (row.get("rater_name") or "").strip()
            rid = (row.get("rater_id") or "").strip()
            if rname and rid != "A1" and not is_owner:
                banned_phrases.add(rname)
            if not rid or rid == "A1":
                continue
            sc = (row.get("final_score_0_5") or "").strip()
            if sc not in VALID_SCORES:
                continue
            it = (row.get("item_id") or "").strip()
            by_rater.setdefault(rid, {})[it] = int(sc)

    # Identify single post-11-26 row (T10) so NC2b matches the exact 250-rating DEV_HISTORY_445 snapshot
    extra_drop = None
    for idx in np.where(sets == "new")[0]:
        it = str(items[idx])
        live_rids = [rid for rid, mp in by_rater.items() if it in mp]
        if len(live_rids) == int(round(C[idx].sum())) + 1:
            for rid in live_rids:
                if len(by_rater[rid]) == 1:
                    extra_drop = (rid, it)
                    break

    rater_assignments_new250: dict[str, tuple[np.ndarray, np.ndarray]] = {}
    C_check = np.zeros_like(C)
    C_check[sets == "old"] = C[sets == "old"]
    for rid, mp in sorted(by_rater.items()):
        idxs, scs = [], []
        for it, sc in sorted(mp.items()):
            if extra_drop is not None and (rid, it) == extra_drop:
                continue
            ix = item_to_idx[it]
            idxs.append(ix)
            scs.append(sc)
            C_check[ix, sc] += 1.0
        if idxs:
            rater_assignments_new250[rid] = (np.array(idxs, dtype=np.int64), np.array(scs, dtype=np.int64))
    if not np.array_equal(C_check, C):
        raise RuntimeError("250-row reconstruction from Exp 09 CSVs did not match DEV_HISTORY_445 C matrix")

    D = {
        "item": items,
        "task": tasks,
        "set": sets,
        "cv5_fold": folds,
        "C": C,
        "P": P,
        "human_mean": P @ SCORES,
        "Q_const": Q_const,
        "Q_cand": Q_cand,
        "Q_fg8": Q_fg8,
    }
    D["Q_oracle"] = build_oof_human_mean_oracle(D)
    return D, rater_assignments_new250, banned_phrases


def make_figure(null_results: dict, out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(12.2, 4.8), dpi=180)
    models = [
        ("candidate-fsc-v1", "cand-fsc-v1"),
        ("FG8_3fam_struct", "FG8_3fam"),
        ("PC1_oof_ordinal_human_mean", "PC1 Oracle"),
    ]
    controls = [
        ("NC1_within_task_forecast_shuffle", "NC1: Within-Task\nForecast Shuffle", "#d95f02"),
        ("NC2_permuted_rater_labels", "NC2: Permuted\nRater Labels", "#7570b3"),
        ("NC3_shuffled_labels_across_tasks", "NC3: Shuffled Labels\nAcross Tasks", "#1b9e77"),
    ]

    # Panel A: Pooled 50-task observed dRPS vs 95% null bands
    ax = axes[0]
    y_positions = []
    y_labels = []
    pos = 0
    for m_key, m_lbl in models:
        obs_val = null_results[m_key]["NC1_within_task_forecast_shuffle"]["pooled"]["dRPS_obs"]
        for c_key, c_lbl, col in controls:
            entry = null_results[m_key][c_key]["pooled"]
            lo, hi = entry["dRPS_null_ci95"]
            mid = entry["dRPS_null_mean"]
            ax.plot([lo, hi], [pos, pos], color=col, linewidth=3.5, alpha=0.75)
            ax.scatter([mid], [pos], color=col, s=26, zorder=3)
            ax.scatter([obs_val], [pos], color="#111111", marker="D", s=34, zorder=4)
            y_positions.append(pos)
            y_labels.append(f"{m_lbl} | {c_lbl.splitlines()[0]}")
            pos += 1
        pos += 0.6

    ax.axvline(0.0, color="#666666", linestyle="--", linewidth=1.0)
    ax.set_yticks(y_positions)
    ax.set_yticklabels(y_labels, fontsize=8)
    ax.invert_yaxis()
    ax.set_xlabel("Paired dRPS vs foldwise set-aware constant (lower = better)")
    ax.set_title("A. Pooled 50 Tasks: Observed dRPS (♦) vs 95% Null Bands", fontsize=10)
    ax.grid(True, linestyle="--", alpha=0.5)

    # Panel B: Strictest falsifier (NC1 within-task shuffle) stratified by Old (75) vs New (100)
    ax2 = axes[1]
    pos2 = 0
    yp2, yl2 = [], []
    for m_key, m_lbl in models:
        for sub, s_lbl, col in (("old", "Old (25t, 75i)", "#e7298a"), ("new", "New (25t, 100i)", "#66a61e")):
            entry = null_results[m_key]["NC1_within_task_forecast_shuffle"][sub]
            lo, hi = entry["dRPS_null_ci95"]
            mid = entry["dRPS_null_mean"]
            obs_v = entry["dRPS_obs"]
            ax2.plot([lo, hi], [pos2, pos2], color=col, linewidth=3.8, alpha=0.78)
            ax2.scatter([mid], [pos2], color=col, s=28, zorder=3)
            ax2.scatter([obs_v], [pos2], color="#111111", marker="D", s=36, zorder=4)
            yp2.append(pos2)
            yl2.append(f"{m_lbl} | {s_lbl}")
            pos2 += 1
        pos2 += 0.5

    ax2.axvline(0.0, color="#666666", linestyle="--", linewidth=1.0)
    ax2.set_yticks(yp2)
    ax2.set_yticklabels(yl2, fontsize=8.5)
    ax2.invert_yaxis()
    ax2.set_xlabel("Paired dRPS vs foldwise set-aware constant (lower = better)")
    ax2.set_title("B. NC1 Within-Task Shuffle by Cohort (♦ vs 95% Null)", fontsize=10)
    ax2.grid(True, linestyle="--", alpha=0.5)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all(out_dir: Path) -> dict:
    verified_hashes = verify_pins()
    D, rater_assignments_new250, banned_phrases = load_all_inputs()

    models = {
        "candidate-fsc-v1": D["Q_cand"],
        "FG8_3fam_struct": D["Q_fg8"],
        "PC1_oof_ordinal_human_mean": D["Q_oracle"],
    }

    boot_metrics = bootstrap_panel(
        P=D["P"],
        Q_const=D["Q_const"],
        models=models,
        tasks=D["task"],
        sets=D["set"],
        draws=DRAWS,
        seed=SEED,
    )

    # Alignment check on candidate-fsc-v1 and FG8_3fam_struct
    if abs(boot_metrics["candidate-fsc-v1"]["pooled"]["RPS"] - 0.068432) > 1e-4:
        raise RuntimeError("candidate-fsc-v1 RPS alignment check failed")
    if abs(boot_metrics["FG8_3fam_struct"]["pooled"]["RPS"] - 0.068497) > 1e-4:
        raise RuntimeError("FG8_3fam_struct RPS alignment check failed")

    # Deterministic independent child seeds from SeedSequence(SEED)
    ss = np.random.SeedSequence(SEED)
    child_seeds = [int(s.generate_state(1)[0]) for s in ss.spawn(5)]

    null_results: dict[str, dict] = {}
    for mname, Q in models.items():
        null_results[mname] = {
            "NC1_within_task_forecast_shuffle": run_nc1_within_task_shuffle(
                P=D["P"], Q=Q, Q_const=D["Q_const"], tasks=D["task"], sets=D["set"], draws=DRAWS, seed=child_seeds[0]
            ),
            "NC2_permuted_rater_labels": run_nc2_permuted_rater_labels(
                C=D["C"], Q=Q, folds=D["cv5_fold"], sets=D["set"], draws=DRAWS, seed=child_seeds[1]
            ),
            "NC2b_within_rater_id_shuffle_new": run_nc2b_within_rater_id_new(
                C=D["C"],
                Q=Q,
                folds=D["cv5_fold"],
                sets=D["set"],
                rater_assignments_new250=rater_assignments_new250,
                draws=DRAWS,
                seed=child_seeds[2],
            ),
            "NC3_shuffled_labels_across_tasks": run_nc3_across_task_shuffle(
                C=D["C"], Q=Q, tasks=D["task"], folds=D["cv5_fold"], sets=D["set"], draws=DRAWS, seed=child_seeds[3], task_block_mode=False
            ),
            "NC3b_task_block_shuffle_within_cohort": run_nc3_across_task_shuffle(
                C=D["C"], Q=Q, tasks=D["task"], folds=D["cv5_fold"], sets=D["set"], draws=DRAWS, seed=child_seeds[4], task_block_mode=True
            ),
        }

    # Adjudicate PREREG hypotheses strictly
    primary_controls = (
        "NC1_within_task_forecast_shuffle",
        "NC2_permuted_rater_labels",
        "NC3_shuffled_labels_across_tasks",
    )
    h0_power = all(
        null_results["PC1_oof_ordinal_human_mean"][c][sub]["pass_rps_95_band"]
        for c in primary_controls
        for sub in ("pooled", "old", "new")
    )
    h1_cand_pooled = all(null_results["candidate-fsc-v1"][c]["pooled"]["pass_rps_95_band"] for c in primary_controls)
    h2_fg8_pooled = all(null_results["FG8_3fam_struct"][c]["pooled"]["pass_rps_95_band"] for c in primary_controls)

    cand_nc1_old = null_results["candidate-fsc-v1"]["NC1_within_task_forecast_shuffle"]["old"]["pass_rps_95_band"]
    cand_nc1_new = null_results["candidate-fsc-v1"]["NC1_within_task_forecast_shuffle"]["new"]["pass_rps_95_band"]
    fg8_nc1_old = null_results["FG8_3fam_struct"]["NC1_within_task_forecast_shuffle"]["old"]["pass_rps_95_band"]
    fg8_nc1_new = null_results["FG8_3fam_struct"]["NC1_within_task_forecast_shuffle"]["new"]["pass_rps_95_band"]
    h3_cohort_nc1 = bool(cand_nc1_old and cand_nc1_new and fg8_nc1_old and fg8_nc1_new)

    if not h0_power:
        overall_verdict = "INCONCLUSIVE — TEST LACKS POWER"
    elif not (h1_cand_pooled and h2_fg8_pooled):
        overall_verdict = "FAIL (diagnostic — judge NOT shown to track item-level signal)"
    elif h3_cohort_nc1:
        overall_verdict = "PASS (diagnostic)"
    else:
        overall_verdict = "PARTIAL PASS / COHORT FAIL (diagnostic)"

    out_dir.mkdir(parents=True, exist_ok=True)
    make_figure(null_results, out_dir / "fig_exp40_falsifier_controls.png")

    # Write flat CSV 1: Observed metric panel (RPS, CE, TVD first; Spearman, Pearson last)
    with (out_dir / "exp40_summary_table_12-02-2026.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "model", "stratum", "n_tasks", "n_artifacts",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_set_const", "dRPS_lo", "dRPS_hi",
            "dCE_vs_set_const", "dCE_lo", "dCE_hi",
            "dTVD_vs_set_const", "dTVD_lo", "dTVD_hi",
            "bias_J_minus_H",
            "Spearman", "Spearman_lo", "Spearman_hi",
            "Pearson", "Pearson_lo", "Pearson_hi",
        ])
        for mname in ("foldwise_set_aware_constant", "candidate-fsc-v1", "FG8_3fam_struct", "PC1_oof_ordinal_human_mean"):
            for sub in ("pooled", "old", "new"):
                e = boot_metrics[mname][sub]
                w.writerow([
                    mname, sub, e["n_tasks"], e["n_artifacts"],
                    f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                    f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                    f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_set_const']:.6f}", f"{e['dRPS_ci95'][0]:.6f}", f"{e['dRPS_ci95'][1]:.6f}",
                    f"{e['dCE_vs_set_const']:.6f}", f"{e['dCE_ci95'][0]:.6f}", f"{e['dCE_ci95'][1]:.6f}",
                    f"{e['dTVD_vs_set_const']:.6f}", f"{e['dTVD_ci95'][0]:.6f}", f"{e['dTVD_ci95'][1]:.6f}",
                    f"{e['bias_judge_minus_human']:.6f}",
                    f"{e['Spearman']:.6f}" if np.isfinite(e["Spearman"]) else "nan",
                    f"{e['Spearman_ci95'][0]:.6f}" if e["Spearman_ci95"][0] is not None else "nan",
                    f"{e['Spearman_ci95'][1]:.6f}" if e["Spearman_ci95"][1] is not None else "nan",
                    f"{e['Pearson']:.6f}" if np.isfinite(e["Pearson"]) else "nan",
                    f"{e['Pearson_ci95'][0]:.6f}" if e["Pearson_ci95"][0] is not None else "nan",
                    f"{e['Pearson_ci95'][1]:.6f}" if e["Pearson_ci95"][1] is not None else "nan",
                ])

    # Write flat CSV 2: Null distributions summary (dRPS, dCE, dTVD)
    with (out_dir / "exp40_null_bands_12-02-2026.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "model", "control", "stratum",
            "dRPS_obs", "dRPS_null_mean", "dRPS_null_lo95", "dRPS_null_hi95", "dRPS_p_null", "pass_rps_95_band",
            "dCE_obs", "dCE_null_mean", "dCE_null_lo95", "dCE_null_hi95", "dCE_p_null", "pass_ce_95_band",
            "dTVD_obs", "dTVD_null_mean", "dTVD_null_lo95", "dTVD_null_hi95", "dTVD_p_null", "pass_tvd_95_band",
        ])
        for mname, cdict in null_results.items():
            for cname, sdict in cdict.items():
                for sub, e in sdict.items():
                    w.writerow([
                        mname, cname, sub,
                        f"{e['dRPS_obs']:.6f}", f"{e['dRPS_null_mean']:.6f}", f"{e['dRPS_null_ci95'][0]:.6f}", f"{e['dRPS_null_ci95'][1]:.6f}", f"{e['dRPS_p_null_le_obs']:.6f}", e["pass_rps_95_band"],
                        f"{e['dCE_obs']:.6f}", f"{e['dCE_null_mean']:.6f}", f"{e['dCE_null_ci95'][0]:.6f}", f"{e['dCE_null_ci95'][1]:.6f}", f"{e['dCE_p_null_le_obs']:.6f}", e["pass_ce_95_band"],
                        f"{e['dTVD_obs']:.6f}", f"{e['dTVD_null_mean']:.6f}", f"{e['dTVD_null_ci95'][0]:.6f}", f"{e['dTVD_null_ci95'][1]:.6f}", f"{e['dTVD_p_null_le_obs']:.6f}", e["pass_tvd_95_band"],
                    ])

    payload = {
        "experiment": "40_falsifier_negative_and_positive_controls_for_fsc_judges_on_175_outputs_start_02Dec2026",
        "date": "12-02-2026",
        "status": "diagnostic, not confirmation",
        "no_dt": True,
        "not_lean_checked_proofs": True,
        "harness_and_model": {
            "analysis": "no model, python on skampere1",
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "matplotlib": matplotlib.__version__,
            "cached_judges": "H2 Astra/Opus (Exps 21/22/25), H4 Astra/Argon/Opus (Exp 28), CPU OOF heads candidate-fsc-v1 (Exp 29) and FG8_3fam_struct (Exp 34)",
        },
        "seed": SEED,
        "child_seeds": child_seeds,
        "draws": DRAWS,
        "completeness_gate": {
            "n_tasks_expected": 50,
            "n_tasks_scored": 50,
            "n_artifacts_expected": 175,
            "n_artifacts_scored": 175,
            "n_ratings_expected": 445,
            "n_ratings_scored": 445,
            "failed_or_skipped_entries": 0,
            "all_pins_verified": True,
        },
        "pinned_sha256": verified_hashes,
        "hypotheses": {
            "H0_power_positive_control_passes_all": h0_power,
            "H1_candidate_fsc_v1_passes_pooled_NC1_NC2_NC3": h1_cand_pooled,
            "H2_FG8_3fam_struct_passes_pooled_NC1_NC2_NC3": h2_fg8_pooled,
            "H3_both_judges_pass_within_task_NC1_on_old_and_new_separately": {
                "pass": h3_cohort_nc1,
                "candidate_fsc_v1_old_NC1": cand_nc1_old,
                "candidate_fsc_v1_new_NC1": cand_nc1_new,
                "FG8_3fam_struct_old_NC1": fg8_nc1_old,
                "FG8_3fam_struct_new_NC1": fg8_nc1_new,
            },
            "overall_verdict": overall_verdict,
        },
        "observed_bootstrap_panel": boot_metrics,
        "null_controls": null_results,
    }
    (out_dir / "exp40_falsifier_12-02-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    privacy_scan_dir(out_dir, banned_phrases)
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
