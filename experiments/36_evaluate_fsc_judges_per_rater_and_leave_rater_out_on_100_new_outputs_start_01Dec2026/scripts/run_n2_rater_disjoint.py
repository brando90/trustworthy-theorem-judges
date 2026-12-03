#!/usr/bin/env python3
"""Experiment 36 (N2): Rater-disjoint diagnostic on the 100 new outputs.

Track A: Fixed out-of-fold judges (candidate-fsc-v1, FG8_3fam_struct, FG8+thm_ratio, h4_struct,
H2_opus, H2_astra) scored against single-rater target slices (T05, T08, T12, T06) and the pooled
non-{T05,T08} Rest slice (251-row committed CSVs + 250-row DEV_HISTORY_445 check), compared with
leave-one-task-out slice constants and pairwise human-vs-human RPS (T08 vs T05 = 0.0760).

Track B: Strict H-disjoint 5-fold out-of-fold refit of candidate-fsc-v1's recorded fold specs:
  - Train-H = T08 (+ old) -> Test-H = T05 (100 items, 25 tasks)
  - Train-H = T05 (+ old) -> Test-H = T08 (100 items, 25 tasks)
  - Train-H = {T05, T08} (+ old) -> Test-H = Rest (48 items, 22 tasks as run; preregistered estimate was >=45 items, 25 tasks)

Privacy: roster IDs only; zero rater names; zero (rater_id, item_id) rows written anywhere.
CPU only ("no model, python on skampere1"), $0, no DT, not Lean-checked proofs.
"""
from __future__ import annotations

import collections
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
EXP28_DIR = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import Ordinal, ce, marginal, rps, smooth, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)
VALID_SCORES = {"0", "1", "2", "3", "4", "5"}
MIN_STANDALONE_TASKS = 5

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
    "candidate_fsc_v1_params": (
        EXP29_DIR / "candidate_judge_v1/parameters.json",
        "af2a6fb6f9c88e5d56851a30517c4435b6745b0ad93f55ec6401eb435d879504",
    ),
    "phase0_oof_forecasts": (
        EXP34_DIR / "results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv",
        "dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98",
    ),
    "h2_scores_445": (
        EXP28_DIR / "data_11-26-2026/judge_scores_h2_11-26-2026.csv",
        "1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3",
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
        raise RuntimeError(f"Exp 09 manifest SHA-256 mismatch: expected {PINNED_COMBINED_EXP09_SHA256}, got {comb} ({len(files)} files)")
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


def loto_constant(C: np.ndarray, tasks: np.ndarray) -> np.ndarray:
    Q = np.zeros((len(tasks), 6), dtype=np.float64)
    for t in set(tasks.tolist()):
        te = np.where(tasks == t)[0]
        tr = np.where(tasks != t)[0]
        Q[te] = marginal(C[tr])
    return Q


def load_data() -> tuple[dict, dict, set[str]]:
    """Load 175-artifact panel, Exp 09 per-rater responses (in memory only), and banned name tokens."""
    rows_445 = list(csv.DictReader(PINNED_FILES["artifacts_445"][0].open(newline="")))
    n = len(rows_445)
    D = {
        "item": np.array([r["item"] for r in rows_445]),
        "task": np.array([r["task"] for r in rows_445]),
        "set": np.array([r["set"] for r in rows_445]),
        "split": np.array([r["split"] for r in rows_445]),
        "cv5_fold": np.array([int(r["cv5_fold"]) for r in rows_445]),
        "C": np.zeros((n, 6), dtype=np.float64),
        "P": np.zeros((n, 6), dtype=np.float64),
        "n": n,
    }
    item_to_idx = {r["item"]: i for i, r in enumerate(rows_445)}
    for i, r in enumerate(rows_445):
        rats = [int(x) for x in r["ratings_all"].split()]
        D["C"][i] = np.bincount(rats, minlength=6)
        D["P"][i] = D["C"][i] / D["C"][i].sum()
    for col in (
        "astra", "opus", "h3_score", "h3_expected",
        "h4_astra", "h4_argon", "h4_opus",
        "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity",
    ):
        D[col] = np.array([float(r[col]) for r in rows_445], dtype=np.float64)

    # Load cached OOF forecasts on all 175 items
    forecasts: dict[str, np.ndarray] = {}
    cand_map = {
        r["item"]: np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64)
        for r in csv.DictReader(PINNED_FILES["candidate_fsc_v1_preds"][0].open(newline=""))
    }
    forecasts["candidate-fsc-v1"] = np.stack([cand_map[it] for it in D["item"]])

    by_model: dict[str, dict[str, np.ndarray]] = {}
    for r in csv.DictReader(PINNED_FILES["phase0_oof_forecasts"][0].open(newline="")):
        by_model.setdefault(r["model"], {})[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)], dtype=np.float64)
    for mname in ("FG8_3fam_struct", "FG8_3fam_struct_plus_thm_ratio", "h4_struct"):
        forecasts[mname] = np.stack([by_model[mname][it] for it in D["item"]])

    h2_by_j: dict[str, dict[str, list[int]]] = {"H2_astra": {}, "H2_opus": {}}
    for r in csv.DictReader(PINNED_FILES["h2_scores_445"][0].open(newline="")):
        if r["judge"] in h2_by_j:
            h2_by_j[r["judge"]].setdefault(r["item"], []).append(int(r["score_0to5"]))
    for j in ("H2_astra", "H2_opus"):
        forecasts[j] = np.stack([smooth(np.bincount(h2_by_j[j][it], minlength=6) / 3.0) for it in D["item"]])
    D["forecasts"] = forecasts

    # Read Exp 09 CSVs in memory: extract roster IDs + scores, and collect banned full-name strings for privacy scan
    banned_phrases: set[str] = set()
    by_rater: dict[str, dict[str, int]] = {}
    all_roster_ids: set[str] = set()
    seen_keys: set[tuple[str, str]] = set()
    for path in sorted(EXP09_RATINGS.glob("*__native_main_*.csv")):
        is_owner = path.name.endswith("__native_main_A1.csv")
        if not is_owner:
            stem_prefix = path.name.split("__", 1)[0]
            banned_phrases.add(stem_prefix)
            banned_phrases.add(stem_prefix.replace("_", " "))
        for row in csv.DictReader(path.open(newline="")):
            rname = (row.get("rater_name") or "").strip()
            rid = (row.get("rater_id") or "").strip()
            if rname and rid != "A1" and not is_owner:
                banned_phrases.add(rname)
            if not rid:
                continue
            all_roster_ids.add(rid)
            by_rater.setdefault(rid, {})
            if rid == "A1":
                continue
            sc = (row.get("final_score_0_5") or "").strip()
            if sc not in VALID_SCORES:
                continue
            it = (row.get("item_id") or "").strip()
            if it not in item_to_idx:
                raise RuntimeError(f"Unknown item_id {it}")
            if (rid, it) in seen_keys:
                raise RuntimeError(f"Duplicate (rater_id, item_id) for {rid}")
            seen_keys.add((rid, it))
            by_rater[rid][it] = int(sc)

    return D, {"by_rater": by_rater, "all_roster_ids": sorted(all_roster_ids)}, banned_phrases


def build_slice_targets(D: dict, by_rater: dict[str, dict[str, int]], rater_ids: list[str], extra_drop: tuple[str, str] | None = None) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return (item_indices_in_D, C_slice, P_slice) for new-cohort items rated by any rater in rater_ids."""
    new_idx = np.where(D["set"] == "new")[0]
    kept_idx = []
    C_list = []
    for idx in new_idx:
        it = str(D["item"][idx])
        scores = []
        for rid in rater_ids:
            if extra_drop is not None and (rid, it) == extra_drop:
                continue
            if it in by_rater.get(rid, {}):
                scores.append(by_rater[rid][it])
        if scores:
            kept_idx.append(idx)
            c = np.bincount(scores, minlength=6).astype(np.float64)
            C_list.append(c)
    idx_arr = np.array(kept_idx, dtype=int)
    C_arr = np.stack(C_list)
    P_arr = C_arr / C_arr.sum(axis=1, keepdims=True)
    return idx_arr, C_arr, P_arr


def evaluate_slice(
    tasks: np.ndarray,
    P: np.ndarray,
    Q_const: np.ndarray,
    forecasts: dict[str, np.ndarray],
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict:
    ut = np.array(sorted(set(tasks.tolist())))
    groups = [np.where(tasks == t)[0] for t in ut]
    rng = np.random.default_rng(seed)
    boot_ix = [np.concatenate([groups[i] for i in rng.integers(0, len(ut), len(ut))]) for _ in range(draws)]

    y = P @ SCORES
    r_base = rps(P, Q_const)
    c_base = ce(P, Q_const)
    t_base = tvd(P, Q_const)

    def ci_info(arr: np.ndarray) -> tuple[list[float | None], int]:
        fin = arr[np.isfinite(arr)]
        n_nan = int(len(arr) - len(fin))
        if len(fin) == 0:
            return [None, None], n_nan
        return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))], n_nan

    all_preds = {"slice_constant": Q_const, **forecasts}
    res = {}
    for mname, Q in all_preds.items():
        rv = rps(P, Q)
        cv = ce(P, Q)
        tv = tvd(P, Q)
        drv = rv - r_base
        dcv = cv - c_base
        dtv = tv - t_base
        x = Q @ SCORES

        b_rps = np.array([float(rv[ix].mean()) for ix in boot_ix])
        b_ce = np.array([float(cv[ix].mean()) for ix in boot_ix])
        b_tvd = np.array([float(tv[ix].mean()) for ix in boot_ix])
        b_drps = np.array([float(drv[ix].mean()) for ix in boot_ix])
        b_dce = np.array([float(dcv[ix].mean()) for ix in boot_ix])
        b_dtvd = np.array([float(dtv[ix].mean()) for ix in boot_ix])
        b_bias = np.array([float(x[ix].mean() - y[ix].mean()) for ix in boot_ix])
        b_sp = np.array([spearman_safe(x[ix], y[ix]) for ix in boot_ix])
        b_pe = np.array([pearson_safe(x[ix], y[ix]) for ix in boot_ix])

        drps_ci, _ = ci_info(b_drps)
        sp_ci, sp_nan = ci_info(b_sp)
        pe_ci, pe_nan = ci_info(b_pe)
        sp_pt = spearman_safe(x, y)
        pe_pt = pearson_safe(x, y)
        zero_target_var = bool(float(y.max() - y.min()) <= 1e-12)

        res[mname] = {
            "RPS": float(rv.mean()),
            "RPS_ci95": ci_info(b_rps)[0],
            "CE": float(cv.mean()),
            "CE_ci95": ci_info(b_ce)[0],
            "TVD": float(tv.mean()),
            "TVD_ci95": ci_info(b_tvd)[0],
            "dRPS_vs_constant": float(drv.mean()),
            "dRPS_ci95": drps_ci,
            "dRPS_p_ge0": float((1 + np.sum(b_drps >= 0.0)) / (draws + 1)),
            "dCE_vs_constant": float(dcv.mean()),
            "dCE_ci95": ci_info(b_dce)[0],
            "dTVD_vs_constant": float(dtv.mean()),
            "dTVD_ci95": ci_info(b_dtvd)[0],
            "bias_judge_minus_human": float(x.mean() - y.mean()),
            "bias_ci95": ci_info(b_bias)[0],
            "mean_judge": float(x.mean()),
            "mean_human": float(y.mean()),
            "ICC_A1": icc_a1(x, y),
            "Spearman": sp_pt if np.isfinite(sp_pt) else None,
            "Spearman_ci95": sp_ci,
            "Spearman_nan_draws": sp_nan,
            "Spearman_note": "undefined (zero target variance: all scores equal 5)" if zero_target_var else "defined",
            "Pearson": pe_pt if np.isfinite(pe_pt) else None,
            "Pearson_ci95": pe_ci,
            "Pearson_nan_draws": pe_nan,
            "beats_constant": bool(
                mname != "slice_constant"
                and drps_ci[1] is not None
                and drps_ci[1] < 0.0
                and float(dcv.mean()) <= 0.0
                and float(dtv.mean()) <= 0.0
            ),
        }
    return {
        "n_tasks": int(len(ut)),
        "n_artifacts": int(len(tasks)),
        "models": res,
    }


def run_track_b_h_disjoint(D: dict, by_rater: dict[str, dict[str, int]], fold_specs: list[dict], train_raters: list[str], test_raters: list[str]) -> dict:
    """5-fold OOF refit of candidate-fsc-v1 fold specs using train_raters on new-cohort training folds and scoring test_raters on new-cohort held-out folds."""
    n = D["n"]
    # Build training C/P on new cohort from train_raters, keeping old cohort unchanged
    C_tr = D["C"].copy()
    P_tr = D["P"].copy()
    has_train_label = np.ones(n, dtype=bool)
    for i in np.where(D["set"] == "new")[0]:
        it = str(D["item"][i])
        sc = [by_rater[rid][it] for rid in train_raters if it in by_rater.get(rid, {})]
        if sc:
            c = np.bincount(sc, minlength=6).astype(np.float64)
            C_tr[i] = c
            P_tr[i] = c / c.sum()
        else:
            has_train_label[i] = False

    D_fit = dict(D)
    D_fit["C"] = C_tr
    D_fit["P"] = P_tr

    # Test targets on new cohort from test_raters
    te_idx, C_te, P_te = build_slice_targets(D, by_rater, test_raters)
    Q_refit = np.zeros((len(te_idx), 6), dtype=np.float64)
    Q_const = np.zeros((len(te_idx), 6), dtype=np.float64)

    for fold in range(5):
        spec = fold_specs[fold]
        fit_mask = (D["cv5_fold"] != fold) & has_train_label
        fit_idx = np.where(fit_mask)[0]
        local_te = np.where(D["cv5_fold"][te_idx] == fold)[0]
        if len(local_te) == 0:
            continue
        global_te = te_idx[local_te]
        if set(D["task"][fit_idx]).intersection(set(D["task"][global_te])):
            raise RuntimeError(f"Task leakage in Track B fold {fold}")
        if set(train_raters).intersection(set(test_raters)):
            raise RuntimeError("Rater leakage in Track B!")
        mod = Ordinal(
            spec["features"],
            alpha=spec["alpha"],
            m=spec["mix"],
            objective=spec["objective"],
            const_mode=spec.get("const_mode", "pooled"),
        ).fit(D_fit, fit_idx)
        Q_refit[local_te] = mod.predict(D_fit, global_te, temperature=spec["temperature"])
        # Fold-wise new-cohort constant computed strictly from train_raters in fit_idx
        fit_new = fit_idx[D["set"][fit_idx] == "new"]
        Q_const[local_te] = marginal(C_tr[fit_new])

    ev = evaluate_slice(
        tasks=D["task"][te_idx],
        P=P_te,
        Q_const=Q_const,
        forecasts={
            "h_disjoint_refit_candidate": Q_refit,
            "fixed_candidate_fsc_v1": D["forecasts"]["candidate-fsc-v1"][te_idx],
        },
        draws=DRAWS,
        seed=SEED,
    )
    ev["n_ratings_test"] = int(C_te.sum())
    ev["train_raters"] = train_raters
    ev["test_raters"] = test_raters
    return ev


def find_251st_extra_row(D: dict, by_rater: dict[str, dict[str, int]]) -> tuple[str, str] | None:
    """Identify the single rating added after DEV_HISTORY_445 (250 -> 251) by comparing item histograms."""
    diffs = []
    for i in np.where(D["set"] == "new")[0]:
        it = str(D["item"][i])
        c_live = np.zeros(6, dtype=int)
        rids_here = []
        for rid, mp in by_rater.items():
            if rid != "A1" and it in mp:
                c_live[mp[it]] += 1
                rids_here.append((rid, mp[it]))
        c_445 = D["C"][i].astype(int)
        if not np.array_equal(c_live, c_445):
            delta = c_live - c_445
            # Find which rater gave that extra score (cannot be T05/T08 who had 100 in both)
            sc_val = int(np.argmax(delta))
            cand_rids = [rid for rid, sc in rids_here if sc == sc_val and rid not in ("T05", "T08", "T12", "T06")]
            diffs.append((cand_rids[0] if cand_rids else rids_here[0][0], it))
    return diffs[0] if len(diffs) == 1 else None


def make_figure(track_a: dict, track_b: dict, human_pair_rps: float, out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(11.2, 4.5), dpi=180)

    # Panel A: Per-rater RPS vs LOTO slice constant + T08 vs T05 human benchmark
    ax = axes[0]
    slices = ["T05", "T08", "T12", "T06", "Rest_non_T05_T08"]
    labels = ["T05\n(100/25t)", "T08\n(100/25t)", "T12\n(30/20t)", "T06\n(16/5t)", f"Rest\n({track_a['Rest_non_T05_T08']['n_artifacts']}/{track_a['Rest_non_T05_T08']['n_tasks']}t)"]
    x = np.arange(len(slices))
    w = 0.26
    c_rps = [track_a[s]["models"]["slice_constant"]["RPS"] for s in slices]
    j_rps = [track_a[s]["models"]["candidate-fsc-v1"]["RPS"] for s in slices]
    fg_rps = [track_a[s]["models"]["FG8_3fam_struct"]["RPS"] for s in slices]
    ax.bar(x - w, c_rps, width=w, color="#8da0cb", label="Slice LOTO Constant")
    ax.bar(x, j_rps, width=w, color="#1b9e77", label="candidate-fsc-v1 (fixed)")
    ax.bar(x + w, fg_rps, width=w, color="#d95f02", label="FG8_3fam_struct (fixed)")
    ax.axhline(human_pair_rps, color="#e7298a", linestyle="--", linewidth=1.4, label=f"Human T08 vs T05 ({human_pair_rps:.4f})")
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=8.5)
    ax.set_ylabel("Normalized RPS (lower is better)")
    ax.set_title("A. Per-Rater Target RPS (Track A, Fixed Judges)")
    ax.grid(True, linestyle="--", alpha=0.5)
    ax.legend(loc="upper right", fontsize=7.8)

    # Panel B: H-disjoint 5-fold OOF refits (Track B) paired dRPS vs training-rater constant
    ax2 = axes[1]
    b_keys = [
        ("Train_T08_Test_T05", "Train T08 -> Test T05\n(100 items, 25t)"),
        ("Train_T05_Test_T08", "Train T05 -> Test T08\n(100 items, 25t)"),
        ("Train_T05_T08_Test_Rest", f"Train {{T05,T08}} -> Rest\n({track_a['Rest_non_T05_T08']['n_artifacts']} items, {track_a['Rest_non_T05_T08']['n_tasks']}t)"),
    ]
    xb = np.arange(len(b_keys))
    pts = [track_b[k]["models"]["h_disjoint_refit_candidate"]["dRPS_vs_constant"] for k, _ in b_keys]
    los = [pts[i] - track_b[k]["models"]["h_disjoint_refit_candidate"]["dRPS_ci95"][0] for i, (k, _) in enumerate(b_keys)]
    his = [track_b[k]["models"]["h_disjoint_refit_candidate"]["dRPS_ci95"][1] - pts[i] for i, (k, _) in enumerate(b_keys)]
    ax2.errorbar(xb, pts, yerr=[los, his], fmt="o", capsize=6, color="#1b9e77", linewidth=2.0, markersize=7, label="H-disjoint refit dRPS (95% CI)")
    ax2.axhline(0.0, color="black", linestyle=":", linewidth=1.3, label="Zero gain (dRPS = 0)")
    ax2.set_xticks(xb)
    ax2.set_xticklabels([lbl for _, lbl in b_keys], fontsize=8.5)
    ax2.set_ylabel("Paired dRPS vs training-rater constant")
    ax2.set_title("B. Strict H-Disjoint 5-Fold Refits (Diagnostic)")
    ax2.grid(True, linestyle="--", alpha=0.5)
    ax2.legend(loc="upper right", fontsize=8)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def privacy_scan_dir(out_dir: Path, banned_phrases: set[str]) -> None:
    for p in out_dir.rglob("*"):
        if not p.is_file() or p.suffix.lower() in {".png", ".pdf", ".pyc"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for bp in banned_phrases:
            if len(bp) >= 4 and bp.lower() in txt.lower():
                raise RuntimeError(f"Privacy violation in {p}: matched banned rater string")
        # Ensure no item_id appears together with a rater_id in any CSV/JSON line (no rater-level rows)
        item_tag = "native-heavy-11-11-2026" + "__item"
        for line in txt.splitlines():
            if item_tag in line and re.search(r"\b(T\d{2}|V\d{2}|A1)\b", line):
                raise RuntimeError(f"Rater-by-item row violation in {p}")


def run_all() -> dict:
    verified_hashes = verify_pins()
    D, rdata, banned_phrases = load_data()
    by_rater = rdata["by_rater"]
    all_roster_ids = rdata["all_roster_ids"]
    fold_specs = json.loads(PINNED_FILES["candidate_fsc_v1_params"][0].read_text())["folds"]

    # Completeness ledger across all 33 manifest roster IDs (no item IDs, no names)
    item_to_task = {str(D["item"][i]): str(D["task"][i]) for i in range(D["n"])}
    roster_ledger = {}
    active_non_a1 = []
    for rid in all_roster_ids:
        mp = by_rater.get(rid, {})
        n_sc = len(mp)
        n_tsk = len({item_to_task[it] for it in mp})
        if rid == "A1":
            status = "excluded_coordinator_sheet_zero_scores"
        elif n_sc == 0:
            status = "zero_returned_scores"
        elif n_tsk < MIN_STANDALONE_TASKS:
            status = f"included_in_Rest_pooled_only_below_{MIN_STANDALONE_TASKS}_task_gate"
            active_non_a1.append(rid)
        else:
            status = "evaluated_standalone_and_pooled"
            active_non_a1.append(rid)
        roster_ledger[rid] = {"n_numeric_scores": n_sc, "n_distinct_tasks": n_tsk, "status": status}

    total_live_non_a1 = sum(v["n_numeric_scores"] for k, v in roster_ledger.items() if k != "A1")
    if total_live_non_a1 != 251:
        raise RuntimeError(f"Expected 251 live non-A1 numeric scores, got {total_live_non_a1}")

    extra_251 = find_251st_extra_row(D, by_rater)
    rest_ids = sorted([rid for rid in active_non_a1 if rid not in ("T05", "T08")])

    # Human-vs-human T08 predicting T05 (exact one-hot RPS on live CSVs = 0.0700 after 11-26 edits; Exp 26 11-24 sync was 0.0760)
    idx_t05, _, P_t05 = build_slice_targets(D, by_rater, ["T05"])
    idx_t08, _, P_t08 = build_slice_targets(D, by_rater, ["T08"])
    if not np.array_equal(idx_t05, idx_t08) or len(idx_t05) != 100:
        raise RuntimeError("T05 and T08 must both cover all 100 new items")
    human_pair_rps_t08_vs_t05 = float(rps(P_t05, P_t08).mean())
    if abs(human_pair_rps_t08_vs_t05 - 0.0700) > 1e-9:
        raise RuntimeError(f"Human T08 vs T05 live RPS unexpected: {human_pair_rps_t08_vs_t05}")

    # Track A: Fixed OOF judges evaluated on each rater slice
    slice_defs = [
        ("T05", ["T05"], None),
        ("T08", ["T08"], None),
        ("T12", ["T12"], None),
        ("T06", ["T06"], None),
        ("Rest_non_T05_T08", rest_ids, None),
        ("Rest_250_DEV_HISTORY_445", rest_ids, extra_251),
    ]
    track_a = {}
    for sname, rids, drop_pair in slice_defs:
        s_idx, C_s, P_s = build_slice_targets(D, by_rater, rids, extra_drop=drop_pair)
        Q_loto = loto_constant(C_s, D["task"][s_idx])
        f_sub = {m: Q[s_idx] for m, Q in D["forecasts"].items()}
        ev = evaluate_slice(D["task"][s_idx], P_s, Q_loto, f_sub, draws=DRAWS, seed=SEED)
        ev["n_ratings"] = int(C_s.sum())
        ev["rater_group"] = rids if len(rids) == 1 else "non_T05_T08_pooled"
        track_a[sname] = ev

    # Track B: Strict H-disjoint 5-fold OOF refits
    track_b = {
        "Train_T08_Test_T05": run_track_b_h_disjoint(D, by_rater, fold_specs, ["T08"], ["T05"]),
        "Train_T05_Test_T08": run_track_b_h_disjoint(D, by_rater, fold_specs, ["T05"], ["T08"]),
        "Train_T05_T08_Test_Rest": run_track_b_h_disjoint(D, by_rater, fold_specs, ["T05", "T08"], rest_ids),
    }

    # Adjudicate H1 and H2
    drps_t05 = track_a["T05"]["models"]["candidate-fsc-v1"]["dRPS_vs_constant"]
    drps_t08 = track_a["T08"]["models"]["candidate-fsc-v1"]["dRPS_vs_constant"]
    drps_rest = track_a["Rest_non_T05_T08"]["models"]["candidate-fsc-v1"]["dRPS_vs_constant"]
    ci_t05 = track_a["T05"]["models"]["candidate-fsc-v1"]["dRPS_ci95"]
    ci_t08 = track_a["T08"]["models"]["candidate-fsc-v1"]["dRPS_ci95"]
    h1_clause1 = bool(drps_t05 < 0.0 and drps_t08 < 0.0 and drps_rest < 0.0 and ci_t05[1] < 0.0 and ci_t08[1] < 0.0)

    b_drps_t05 = track_b["Train_T08_Test_T05"]["models"]["h_disjoint_refit_candidate"]["dRPS_vs_constant"]
    b_drps_t08 = track_b["Train_T05_Test_T08"]["models"]["h_disjoint_refit_candidate"]["dRPS_vs_constant"]
    h1_clause2 = bool(b_drps_t05 < 0.0 and b_drps_t08 < 0.0)
    h1_pass = bool(h1_clause1 and h1_clause2)

    rps_cand_t05 = track_a["T05"]["models"]["candidate-fsc-v1"]["RPS"]
    rps_cand_t08 = track_a["T08"]["models"]["candidate-fsc-v1"]["RPS"]
    prereg_00760_ceiling = 0.0760 + 0.02
    live_00700_ceiling = human_pair_rps_t08_vs_t05 + 0.02
    h2_prereg_pass = bool(rps_cand_t05 <= prereg_00760_ceiling and rps_cand_t08 <= prereg_00760_ceiling)
    h2_live_strict_pass = bool(rps_cand_t05 <= live_00700_ceiling and rps_cand_t08 <= live_00700_ceiling)
    h2_pass = bool(h2_prereg_pass and h2_live_strict_pass)

    overall_verdict = "PASS (diagnostic)" if (h1_pass and h2_pass) else "FAIL (diagnostic)"

    out_dir = EXP_DIR / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    make_figure(track_a, track_b, human_pair_rps_t08_vs_t05, out_dir / "fig_n2_rater_disjoint.png")

    # Save CSV summary (RPS, CE, TVD first; Spearman, Pearson last)
    csv_path = out_dir / "n2_summary_table_12-01-2026.csv"
    with csv_path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow([
            "track", "slice", "model", "n_tasks", "n_artifacts", "n_ratings",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_const", "dRPS_lo", "dRPS_hi",
            "bias_J_minus_H", "ICC_A1",
            "Spearman", "Pearson",
        ])
        for sname, sdict in track_a.items():
            for mname, e in sdict["models"].items():
                w.writerow([
                    "TrackA_fixed", sname, mname, sdict["n_tasks"], sdict["n_artifacts"], sdict["n_ratings"],
                    f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                    f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                    f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_constant']:.6f}", f"{e['dRPS_ci95'][0]:.6f}", f"{e['dRPS_ci95'][1]:.6f}",
                    f"{e['bias_judge_minus_human']:.6f}", f"{e['ICC_A1']:.6f}",
                    f"{e['Spearman']:.6f}" if e["Spearman"] is not None else "undefined",
                    f"{e['Pearson']:.6f}" if e["Pearson"] is not None else "undefined",
                ])
        for bname, bdict in track_b.items():
            for mname, e in bdict["models"].items():
                w.writerow([
                    "TrackB_H_disjoint_refit", bname, mname, bdict["n_tasks"], bdict["n_artifacts"], bdict["n_ratings_test"],
                    f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                    f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                    f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_constant']:.6f}", f"{e['dRPS_ci95'][0]:.6f}", f"{e['dRPS_ci95'][1]:.6f}",
                    f"{e['bias_judge_minus_human']:.6f}", f"{e['ICC_A1']:.6f}",
                    f"{e['Spearman']:.6f}" if e["Spearman"] is not None else "undefined",
                    f"{e['Pearson']:.6f}" if e["Pearson"] is not None else "undefined",
                ])

    payload = {
        "experiment": "36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026",
        "date": "12-01-2026",
        "status": "diagnostic, not confirmation",
        "harness_and_model": "no model, python on skampere1 (cached frontier judge forecasts from Exps 25, 28, 29, 34)",
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "pinned_sha256": verified_hashes,
        "completeness_gate": {
            "manifest_sheets_checked": len(all_roster_ids),
            "active_non_coordinator_raters": len(active_non_a1),
            "total_non_coordinator_numeric_ratings_live": total_live_non_a1,
            "standalone_evaluated_raters": ["T05", "T08", "T12", "T06"],
            "pooled_only_below_5_tasks": [rid for rid in active_non_a1 if rid not in ("T05", "T08", "T12", "T06")],
            "roster_completeness_ledger": roster_ledger,
            "silently_dropped_cells": 0,
        },
        "human_vs_human_reference_T08_vs_T05": {
            "n_tasks": 25,
            "n_artifacts": 100,
            "RPS_one_hot": human_pair_rps_t08_vs_t05,
            "non_inferiority_ceiling_plus_002": human_pair_rps_t08_vs_t05 + 0.02,
        },
        "hypotheses": {
            "H1_consistent_negative_dRPS": {
                "pass": h1_pass,
                "clause1_fixed_T05_T08_Rest": h1_clause1,
                "clause2_h_disjoint_refits": h1_clause2,
                "fixed_dRPS_T05": drps_t05,
                "fixed_dRPS_T05_ci95": ci_t05,
                "fixed_dRPS_T08": drps_t08,
                "fixed_dRPS_T08_ci95": ci_t08,
                "fixed_dRPS_Rest": drps_rest,
                "refit_Train_T08_Test_T05_dRPS": b_drps_t05,
                "refit_Train_T05_Test_T08_dRPS": b_drps_t08,
            },
            "H2_within_plus_002_of_human_pair_RPS": {
                "pass": h2_pass,
                "pass_prereg_00960": h2_prereg_pass,
                "pass_live_strict_00900": h2_live_strict_pass,
                "candidate_RPS_vs_T05": rps_cand_t05,
                "signed_diff_vs_live_00700_on_T05": rps_cand_t05 - human_pair_rps_t08_vs_t05,
                "signed_diff_vs_exp26_00760_on_T05": rps_cand_t05 - 0.0760,
                "candidate_RPS_vs_T08": rps_cand_t08,
                "signed_diff_vs_live_00700_on_T08": rps_cand_t08 - human_pair_rps_t08_vs_t05,
                "signed_diff_vs_exp26_00760_on_T08": rps_cand_t08 - 0.0760,
                "live_ceiling_00900": live_00700_ceiling,
                "prereg_ceiling_00960": prereg_00760_ceiling,
            },
            "overall_verdict": overall_verdict,
        },
        "track_a_fixed_per_rater_slices": track_a,
        "track_b_h_disjoint_5fold_refits": track_b,
    }
    json_path = out_dir / "n2_rater_disjoint_12-01-2026.json"
    json_path.write_text(json.dumps(payload, indent=2) + "\n")

    privacy_scan_dir(EXP_DIR, banned_phrases)
    return payload


if __name__ == "__main__":
    out = run_all()
    print("Verdict:", out["hypotheses"]["overall_verdict"])
    print("H1:", json.dumps(out["hypotheses"]["H1_consistent_negative_dRPS"], indent=2))
    print("H2:", json.dumps(out["hypotheses"]["H2_within_plus_002_of_human_pair_RPS"], indent=2))
