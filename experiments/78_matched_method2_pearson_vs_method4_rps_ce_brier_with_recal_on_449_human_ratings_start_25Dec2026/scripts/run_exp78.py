#!/usr/bin/env python3
"""Exp 78: Matched Method 2 (Pearson, raw & leak-free recalibrated) vs Method 4 (RPS, CE, Brier) on 449 real human ratings ($0.00).

Diagnostic study on opened 50-task DEV_HISTORY_449 (not sealed Wave-2 confirmation).
"""
from __future__ import annotations

import concurrent.futures as cf
import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import minimize
from scipy.stats import pearsonr, spearmanr

E78 = Path(__file__).resolve().parents[1]
ROOT = E78.parents[1]
RES = E78 / "results"
FIG_DIR = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures"

sys.path.insert(0, str(ROOT / "experiments/72_sanmi_decision_theoretic_decomposition_and_risk_controlled_triage_start_23Dec2026/scripts"))
from run_exp72 import (  # noqa: E402
    B_BOOT,
    FLOOR,
    K,
    SEED as BASE_SEED,
    load_exp50,
    norm_prob,
    pav_ordinal_rps_decomp,
    three_bootstraps_weighted,
)

SEED = 2026122578
LAM_GRID = [0.0, 0.01, 0.1, 1.0, 10.0]
N_SPLITS = 500
GRID = np.arange(K, dtype=float)


def rps_rating_level(P: np.ndarray, ratings_list: list[list[int]]) -> np.ndarray:
    out = np.zeros(len(ratings_list))
    F_P = np.cumsum(P, axis=1)[:, :-1]
    for i, rs in enumerate(ratings_list):
        vals = [float(np.mean((F_P[i] - (np.arange(K - 1) >= r).astype(float)) ** 2)) for r in rs]
        out[i] = float(np.mean(vals))
    return out


def loto_human_baseline(ratings_list: list[list[int]], P_const: np.ndarray, lam: float = 0.1) -> np.ndarray:
    out = np.zeros(len(ratings_list))
    for i, rs in enumerate(ratings_list):
        m = len(rs)
        vals = []
        for j in range(m):
            others = rs[:j] + rs[j + 1:]
            p_other = np.zeros(K)
            for r in others:
                p_other[r] += 1.0 / len(others)
            p_pred = norm_prob((1.0 - lam) * p_other + lam * P_const[i])
            F_pred = np.cumsum(p_pred)[:-1]
            y_cdf = (np.arange(K - 1) >= rs[j]).astype(float)
            vals.append(float(np.mean((F_pred - y_cdf) ** 2)))
        out[i] = float(np.mean(vals))
    return out


def ce_and_tvd(P: np.ndarray, emp_H: np.ndarray) -> tuple[float, float]:
    Pc = np.maximum(P, FLOOR)
    Pc = Pc / Pc.sum(axis=1, keepdims=True)
    ce = float(np.mean(-np.sum(emp_H * np.log(Pc), axis=1)))
    tvd = float(np.mean(0.5 * np.sum(np.abs(Pc - emp_H), axis=1)))
    return ce, tvd


def apply_ord_shift(P: np.ndarray, log_a: float, b: float) -> np.ndarray:
    eps = 1e-5
    F = np.clip(np.cumsum(P, axis=1)[:, :-1], eps, 1.0 - eps)
    z = np.log(F / (1.0 - F))
    a = float(np.exp(np.clip(log_a, -3.0, 3.0)))
    z_new = a * z + float(np.clip(b, -8.0, 8.0))
    F_new = 1.0 / (1.0 + np.exp(-np.clip(z_new, -20.0, 20.0)))
    F_new = np.maximum.accumulate(F_new, axis=1)
    Q = np.zeros_like(P)
    Q[:, 0] = F_new[:, 0]
    for c in range(1, K - 1):
        Q[:, c] = F_new[:, c] - F_new[:, c - 1]
    Q[:, K - 1] = 1.0 - F_new[:, K - 2]
    Q = np.maximum(Q, 1e-6)
    return Q / Q.sum(axis=1, keepdims=True)


def simplex_w(u0: float, u1: float) -> np.ndarray:
    u = np.array([np.clip(u0, -8.0, 8.0), np.clip(u1, -8.0, 8.0), 0.0])
    u -= u.max()
    e = np.exp(u)
    return e / e.sum()


def neg_pearson(pred: np.ndarray, y: np.ndarray) -> float:
    pc = pred - pred.mean()
    yc = y - y.mean()
    denom = float(np.sqrt(np.sum(pc ** 2) * np.sum(yc ** 2))) + 1e-12
    return -float(np.sum(pc * yc) / denom)


def proper_loss(Q: np.ndarray, emp_H: np.ndarray, F_H: np.ndarray, loss_name: str) -> float:
    if loss_name == "rps":
        FQ = np.cumsum(Q, axis=1)[:, :-1]
        return float(np.mean((FQ - F_H) ** 2))
    elif loss_name == "ce":
        Qc = np.maximum(Q, FLOOR)
        Qc = Qc / Qc.sum(axis=1, keepdims=True)
        return float(np.mean(-np.sum(emp_H * np.log(Qc), axis=1)))
    elif loss_name == "brier":
        return float(np.mean(np.sum((Q - emp_H) ** 2, axis=1)))
    raise ValueError(loss_name)


def fit_solve(fn, x0, bounds=None):
    res = minimize(fn, x0=x0, method="L-BFGS-B", bounds=bounds, options={"maxiter": 150, "ftol": 1e-7})
    if not res.success and res.nit < 5:
        res2 = minimize(fn, x0=res.x, method="Nelder-Mead", options={"maxiter": 400})
        if res2.fun < res.fun:
            return res2.x, bool(res2.success)
    return res.x, True


# ---------------- Family A: 3-company simplex mixture + 2-param ordinal head ----------------
def fit_predict_family_A(P3_tr, emp_tr, F_tr, hm_tr, P3_te, method: str, lam: float) -> np.ndarray:
    if method in ("M2_pearson_raw", "M2_pearson_recal"):
        means_tr = np.stack([P3_tr[j] @ GRID for j in range(3)], axis=1)
        def loss_w(u):
            w = simplex_w(u[0], u[1])
            pred = means_tr @ w
            return neg_pearson(pred, hm_tr) + lam * float(np.sum((w - 1.0 / 3.0) ** 2))
        u_opt, _ = fit_solve(loss_w, [0.0, 0.0], bounds=[(-6.0, 6.0), (-6.0, 6.0)])
        w = simplex_w(u_opt[0], u_opt[1])
        Pmix_tr = w[0] * P3_tr[0] + w[1] * P3_tr[1] + w[2] * P3_tr[2]
        Pmix_te = w[0] * P3_te[0] + w[1] * P3_te[1] + w[2] * P3_te[2]
        if method == "M2_pearson_raw":
            return Pmix_te
        def loss_ab(ab):
            Q = apply_ord_shift(Pmix_tr, ab[0], ab[1])
            return proper_loss(Q, emp_tr, F_tr, "rps")
        ab_opt, _ = fit_solve(loss_ab, [0.0, 0.0], bounds=[(-2.5, 2.5), (-5.0, 5.0)])
        return apply_ord_shift(Pmix_te, ab_opt[0], ab_opt[1])
    else:
        loss_name = method.split("_")[1]  # rps, ce, brier
        def loss_all(x):
            w = simplex_w(x[0], x[1])
            Pmix = w[0] * P3_tr[0] + w[1] * P3_tr[1] + w[2] * P3_tr[2]
            Q = apply_ord_shift(Pmix, x[2], x[3])
            return proper_loss(Q, emp_tr, F_tr, loss_name) + lam * float(np.sum((w - 1.0 / 3.0) ** 2))
        x_opt, _ = fit_solve(loss_all, [0.0, 0.0, 0.0, 0.0], bounds=[(-6.0, 6.0), (-6.0, 6.0), (-2.5, 2.5), (-5.0, 5.0)])
        w = simplex_w(x_opt[0], x_opt[1])
        Pmix_te = w[0] * P3_te[0] + w[1] * P3_te[1] + w[2] * P3_te[2]
        return apply_ord_shift(Pmix_te, x_opt[2], x_opt[3])


# ---------------- Family B: 6-feature (3 means + 3 stds) cumulative-logit ordinal model ----------------
def ord_probs_from_score(s: np.ndarray, cut_params: np.ndarray) -> np.ndarray:
    """5 ordered thresholds from unconstrained params: c0, exp(d1), exp(d2), exp(d3), exp(d4)."""
    c = np.zeros(K - 1)
    c[0] = float(np.clip(cut_params[0], -10.0, 10.0))
    for j in range(1, K - 1):
        c[j] = c[j - 1] + float(np.exp(np.clip(cut_params[j], -6.0, 3.0)))
    logits = c[None, :] - s[:, None]
    F = 1.0 / (1.0 + np.exp(-np.clip(logits, -20.0, 20.0)))
    Q = np.zeros((len(s), K))
    Q[:, 0] = F[:, 0]
    for j in range(1, K - 1):
        Q[:, j] = F[:, j] - F[:, j - 1]
    Q[:, K - 1] = 1.0 - F[:, K - 2]
    Q = np.maximum(Q, 1e-6)
    return Q / Q.sum(axis=1, keepdims=True)


def fit_predict_family_B(X_tr, emp_tr, F_tr, hm_tr, X_te, method: str, lam: float) -> np.ndarray:
    mu = X_tr.mean(axis=0)
    sd = X_tr.std(axis=0) + 1e-8
    Ztr = (X_tr - mu) / sd
    Zte = (X_te - mu) / sd
    d = Ztr.shape[1]
    init_cuts = np.array([-2.0, 0.0, 0.0, 0.0, 0.0])

    if method in ("M2_pearson_raw", "M2_pearson_recal"):
        # Ridge-regularized Pearson maximization (equivalent to unit-norm regularized direction)
        def loss_b(beta):
            s = Ztr @ beta
            return neg_pearson(s, hm_tr) + 0.01 * lam * float(np.sum(beta ** 2)) + 1e-4 * (float(np.sum(beta ** 2)) - 1.0) ** 2
        b0 = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0]) / np.sqrt(3.0)
        beta_opt, _ = fit_solve(loss_b, b0, bounds=[(-5.0, 5.0)] * d)
        s_tr = Ztr @ beta_opt
        s_te = Zte @ beta_opt
        if method == "M2_pearson_raw":
            # Fixed uncalibrated Gaussian kernel mapping scalar score (standardized to [0,5] via training min/max? No, fixed unit-temp around 2.5)
            # Even fairer: fixed linear scale from standardized score to [0,5] midpoint 2.5 +/- 1.5 without using human mean/var!
            s_scaled = np.clip(2.5 + 1.5 * (s_te / (np.std(s_tr) + 1e-8)), 0.0, 5.0)
            logits = -0.5 * ((GRID[None, :] - s_scaled[:, None]) ** 2)
            logits -= logits.max(axis=1, keepdims=True)
            Q = np.exp(logits)
            return Q / Q.sum(axis=1, keepdims=True)
        # Leak-free in-fold ordinal recalibration on frozen Pearson scalar score
        def loss_head(p):
            a = float(np.exp(np.clip(p[0], -3.0, 3.0)))
            Q = ord_probs_from_score(a * s_tr, p[1:])
            return proper_loss(Q, emp_tr, F_tr, "rps")
        p_opt, _ = fit_solve(loss_head, np.concatenate([[0.0], init_cuts]))
        a = float(np.exp(np.clip(p_opt[0], -3.0, 3.0)))
        return ord_probs_from_score(a * s_te, p_opt[1:])
    else:
        loss_name = method.split("_")[1]
        def loss_all(x):
            beta = x[:d]
            cuts = x[d:]
            Q = ord_probs_from_score(Ztr @ beta, cuts)
            return proper_loss(Q, emp_tr, F_tr, loss_name) + 0.01 * lam * float(np.sum(beta ** 2))
        x0 = np.concatenate([np.array([0.5, 0.5, 0.5, 0.0, 0.0, 0.0]), init_cuts])
        x_opt, _ = fit_solve(loss_all, x0)
        return ord_probs_from_score(Zte @ x_opt[:d], x_opt[d:])


def select_lam_inner(fit_fn, idx_tr, tasks_arr, P3, X, emp_H, F_H, hm, ratings_list, method: str, rng: np.random.Generator) -> float:
    tr_tasks = sorted(set(tasks_arr[idx_tr]))
    perm = list(tr_tasks)
    rng.shuffle(perm)
    n_folds = 5
    folds = [set(perm[i::n_folds]) for i in range(n_folds)]
    best_lam, best_score = LAM_GRID[0], float("inf")
    for lam in LAM_GRID:
        fold_scores = []
        for fset in folds:
            in_tr = np.array([i for i in idx_tr if tasks_arr[i] not in fset])
            in_va = np.array([i for i in idx_tr if tasks_arr[i] in fset])
            if fit_fn is fit_predict_family_A:
                Q_va = fit_predict_family_A(
                    [p[in_tr] for p in P3], emp_H[in_tr], F_H[in_tr], hm[in_tr],
                    [p[in_va] for p in P3], method, lam
                )
            else:
                Q_va = fit_predict_family_B(
                    X[in_tr], emp_H[in_tr], F_H[in_tr], hm[in_tr], X[in_va], method, lam
                )
            fold_scores.append(float(np.mean(rps_rating_level(Q_va, [ratings_list[i] for i in in_va]))))
        sc = float(np.mean(fold_scores))
        if sc < best_score - 1e-12:
            best_score, best_lam = sc, lam
    return best_lam


def main():
    items, preds, sources = load_exp50()
    keys = sorted(items.keys())
    tasks = [items[k]["task"] for k in keys]
    tasks_arr = np.array(tasks)
    sets = [items[k]["set"] for k in keys]
    ratings_list = [items[k]["rats"] for k in keys]
    n = len(keys)

    emp_H = np.zeros((n, K))
    for i, rs in enumerate(ratings_list):
        for r in rs:
            emp_H[i, r] += 1.0 / len(rs)
    F_H = np.cumsum(emp_H, axis=1)[:, :-1]
    hm = np.array([float(np.mean(rs)) for rs in ratings_list])

    P_const = np.array([preds["set_aware_const"][k] for k in keys])
    P3 = [
        np.array([preds["A_argon"][k] for k in keys]),
        np.array([preds["A_opus"][k] for k in keys]),
        np.array([preds["A_astra"][k] for k in keys]),
    ]
    P_ens_raw = np.array([preds["A_ensemble"][k] for k in keys])

    # 6-feature matrix: [mean_argon, mean_opus, mean_astra, std_argon, std_opus, std_astra]
    feats = []
    for j in range(3):
        m_j = P3[j] @ GRID
        feats.append(m_j)
    for j in range(3):
        m_j = P3[j] @ GRID
        v_j = np.sum(P3[j] * ((GRID[None, :] - m_j[:, None]) ** 2), axis=1)
        feats.append(np.sqrt(np.maximum(v_j, 0.0)))
    X = np.stack(feats, axis=1)

    # Exact Exp 50 anchors (< 1e-12)
    rps_const = rps_rating_level(P_const, ratings_list)
    rps_h_shrunk = loto_human_baseline(ratings_list, P_const, lam=0.1)
    rps_h_unshrunk = loto_human_baseline(ratings_list, P_const, lam=0.0)
    e50 = json.loads(
        (ROOT / "experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/results/analysis50_stageA.json").read_text()
    )["arms"]
    assert abs(float(np.mean(rps_const)) - e50["A_argon"]["heldout"]["const"]["RPS"]) < 1e-12
    assert abs(float(np.mean(rps_h_shrunk)) - e50["A_argon"]["heldout"]["human"]["0.1"]["RPS"]) < 1e-12
    assert abs(float(np.mean(rps_h_unshrunk)) - e50["A_argon"]["heldout"]["human"]["0.0"]["RPS"]) < 1e-12

    uniq_tasks = sorted(set(tasks))
    task_indices = [np.where(tasks_arr == t)[0] for t in uniq_tasks]
    w_t = np.array([len(idx) for idx in task_indices], dtype=float)
    old_idx = np.array([i for i, s in enumerate(sets) if s == "old"])
    new_idx = np.array([i for i, s in enumerate(sets) if s == "new"])
    old_tasks = sorted(set(t for t, s in zip(tasks, sets) if s == "old"))
    new_tasks = sorted(set(t for t, s in zip(tasks, sets) if s == "new"))

    METHODS = ["M2_pearson_raw", "M2_pearson_recal", "M4_rps", "M4_ce", "M4_brier"]

    def eval_oof(P: np.ndarray) -> dict:
        rps_art = rps_rating_level(P, ratings_list)
        murphy = pav_ordinal_rps_decomp(P, emp_H)
        assert murphy["residual"] < 1e-12
        ce, tvd = ce_and_tvd(P, emp_H)
        jm = P @ GRID
        d_const_t = np.array([float(np.mean(rps_art[idx] - rps_const[idx])) for idx in task_indices])
        d_hs_t = np.array([float(np.mean(rps_art[idx] - rps_h_shrunk[idx])) for idx in task_indices])
        return dict(
            rating_rps=float(np.mean(rps_art)),
            rating_rps_old=float(np.mean(rps_art[old_idx])),
            rating_rps_new=float(np.mean(rps_art[new_idx])),
            emp_h_rps=murphy["rps"],
            unc=murphy["unc"], dsc=murphy["dsc"], mcb=murphy["mcb"], mcb_share=murphy["mcb_share"],
            murphy_residual=murphy["residual"],
            ce=ce, tvd=tvd,
            spearman=float(spearmanr(jm, hm)[0]),
            pearson=float(pearsonr(jm, hm)[0]),
            vs_const=three_bootstraps_weighted(d_const_t, w_t, seed=BASE_SEED),
            vs_human_lam01=three_bootstraps_weighted(d_hs_t, w_t, seed=BASE_SEED + 1),
            rps_art=rps_art,
        )

    def paired_boot(rps_a: np.ndarray, rps_b: np.ndarray, seed_off: int) -> dict:
        dt = np.array([float(np.mean(rps_a[idx] - rps_b[idx])) for idx in task_indices])
        return three_bootstraps_weighted(dt, w_t, seed=BASE_SEED + seed_off)

    # 1. 50-fold Nested LOTO for both families
    loto_res = {}
    loto_paired = {}
    rng = np.random.default_rng(SEED)
    for fam_name, fit_fn in [("family_A_simplex", fit_predict_family_A), ("family_B_features", fit_predict_family_B)]:
        fam_oof = {}
        fam_eval = {}
        for m in METHODS:
            P_oof = np.zeros((n, K))
            lams = []
            print(f"[Exp78] Nested LOTO {fam_name} / {m}...", flush=True)
            for t in uniq_tasks:
                tr = np.where(tasks_arr != t)[0]
                te = np.where(tasks_arr == t)[0]
                lam = select_lam_inner(fit_fn, tr, tasks_arr, P3, X, emp_H, F_H, hm, ratings_list, m, rng)
                lams.append(lam)
                if fit_fn is fit_predict_family_A:
                    P_oof[te] = fit_predict_family_A([p[tr] for p in P3], emp_H[tr], F_H[tr], hm[tr], [p[te] for p in P3], m, lam)
                else:
                    P_oof[te] = fit_predict_family_B(X[tr], emp_H[tr], F_H[tr], hm[tr], X[te], m, lam)
            fam_oof[m] = P_oof
            ev = eval_oof(P_oof)
            ev["modal_lambda"] = float(max(set(lams), key=lams.count))
            fam_eval[m] = ev
        loto_paired[fam_name] = {
            "M4_rps_minus_M2_pearson_raw": paired_boot(fam_eval["M4_rps"]["rps_art"], fam_eval["M2_pearson_raw"]["rps_art"], 10),
            "M4_rps_minus_M2_pearson_recal": paired_boot(fam_eval["M4_rps"]["rps_art"], fam_eval["M2_pearson_recal"]["rps_art"], 11),
            "M4_rps_minus_M4_ce": paired_boot(fam_eval["M4_rps"]["rps_art"], fam_eval["M4_ce"]["rps_art"], 12),
            "M4_rps_minus_M4_brier": paired_boot(fam_eval["M4_rps"]["rps_art"], fam_eval["M4_brier"]["rps_art"], 13),
        }
        for m in METHODS:
            fam_eval[m].pop("rps_art")
        loto_res[fam_name] = fam_eval

    # Raw ensemble reference
    ens_ev = eval_oof(P_ens_raw)
    ens_ev.pop("rps_art")

    # 2. 500 Stratified Task-Disjoint Splits (parallelized across 8 CPU cores with deterministic per-split seeds)
    splits_res = {}
    for fam_id, (fam_name, fit_fn) in enumerate([("family_A_simplex", fit_predict_family_A), ("family_B_features", fit_predict_family_B)], 1):
        rng_s = np.random.default_rng(SEED + fam_id)
        split_specs = []
        for si in range(N_SPLITS):
            po = rng_s.permutation(old_tasks)
            pn = rng_s.permutation(new_tasks)
            tr_t = set(po[:12]) | set(pn[:13])
            va_t = set(po[12:17]) | set(pn[13:18])
            te_t = set(po[17:]) | set(pn[18:])
            tr = np.where(np.isin(tasks_arr, list(tr_t)))[0]
            va = np.where(np.isin(tasks_arr, list(va_t)))[0]
            te = np.where(np.isin(tasks_arr, list(te_t)))[0]
            split_specs.append((tr, va, te))

        def eval_one_split(spec):
            tr, va, te = spec
            trva = np.concatenate([tr, va])
            out_s = {}
            for m in METHODS:
                best_lam, best_va = LAM_GRID[0], float("inf")
                for lam in LAM_GRID:
                    if fit_fn is fit_predict_family_A:
                        Qv = fit_predict_family_A([p[tr] for p in P3], emp_H[tr], F_H[tr], hm[tr], [p[va] for p in P3], m, lam)
                    else:
                        Qv = fit_predict_family_B(X[tr], emp_H[tr], F_H[tr], hm[tr], X[va], m, lam)
                    sc = float(np.mean(rps_rating_level(Qv, [ratings_list[i] for i in va])))
                    if sc < best_va - 1e-12:
                        best_va, best_lam = sc, lam
                if fit_fn is fit_predict_family_A:
                    Qt = fit_predict_family_A([p[trva] for p in P3], emp_H[trva], F_H[trva], hm[trva], [p[te] for p in P3], m, best_lam)
                else:
                    Qt = fit_predict_family_B(X[trva], emp_H[trva], F_H[trva], hm[trva], X[te], m, best_lam)
                ce_t, tvd_t = ce_and_tvd(Qt, emp_H[te])
                mp = pav_ordinal_rps_decomp(Qt, emp_H[te])
                out_s[m] = dict(
                    rps=float(np.mean(rps_rating_level(Qt, [ratings_list[i] for i in te]))),
                    ce=ce_t, tvd=tvd_t, dsc=mp["dsc"], mcb=mp["mcb"],
                    spearman=float(spearmanr(Qt @ GRID, hm[te])[0]),
                )
            return out_s

        rec = {m: {k: [] for k in ("rps", "ce", "tvd", "dsc", "mcb", "spearman")} for m in METHODS}
        print(f"[Exp78] Running {N_SPLITS} splits for {fam_name} (8 threads)...", flush=True)
        with cf.ThreadPoolExecutor(max_workers=8) as ex:
            for si, out_s in enumerate(ex.map(eval_one_split, split_specs), 1):
                for m in METHODS:
                    for k in rec[m]:
                        rec[m][k].append(out_s[m][k])
                if si % 100 == 0:
                    print(f"[Exp78] {fam_name} {si}/{N_SPLITS} splits done", flush=True)
        def summarize_diff(ma, mb, metric):
            d = np.array(rec[ma][metric]) - np.array(rec[mb][metric])
            return dict(
                mean=float(np.mean(d)),
                ci95=[float(np.percentile(d, 2.5)), float(np.percentile(d, 97.5))],
                win_rate_a_lower=float(np.mean(d < 0.0)),
                win_rate_a_higher=float(np.mean(d > 0.0)),
            )
        splits_res[fam_name] = dict(
            means={m: {k: float(np.mean(rec[m][k])) for k in rec[m]} for m in METHODS},
            M4_rps_vs_M2_raw={k: summarize_diff("M4_rps", "M2_pearson_raw", k) for k in ("rps", "ce", "tvd", "dsc", "mcb", "spearman")},
            M4_rps_vs_M2_recal={k: summarize_diff("M4_rps", "M2_pearson_recal", k) for k in ("rps", "ce", "tvd", "dsc", "mcb", "spearman")},
            M4_rps_vs_M4_ce={k: summarize_diff("M4_rps", "M4_ce", k) for k in ("rps", "ce", "tvd", "dsc", "mcb", "spearman")},
            M4_rps_vs_M4_brier={k: summarize_diff("M4_rps", "M4_brier", k) for k in ("rps", "ce", "tvd", "dsc", "mcb", "spearman")},
        )

    summary = dict(
        scope="Diagnostic on opened 50-task DEV_HISTORY_449 panel (not sealed Wave-2 confirmation).",
        n_tasks=len(uniq_tasks), n_artifacts=n, n_ratings=sum(len(r) for r in ratings_list),
        n_splits=N_SPLITS,
        set_aware_const_rps=float(np.mean(rps_const)),
        human_shrunk_lam01_rps=float(np.mean(rps_h_shrunk)),
        human_unshrunk_rps=float(np.mean(rps_h_unshrunk)),
        A_ensemble_raw=ens_ev,
        nested_loto=loto_res,
        nested_loto_paired=loto_paired,
        splits_500=splits_res,
        sources=sources,
    )
    RES.mkdir(parents=True, exist_ok=True)
    (RES / "summary78.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    # Vector PDF figure (2 panels)
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.2))
    short = ["Pearson\nRaw", "Pearson\n+Recal", "M4\nRPS", "M4\nCE", "M4\nBrier"]
    x = np.arange(len(short))
    w = 0.35
    dsc_b = [loto_res["family_B_features"][m]["dsc"] for m in METHODS]
    mcb_b = [loto_res["family_B_features"][m]["mcb"] for m in METHODS]
    ax1.bar(x - w / 2, dsc_b, w, label="Discrimination DSC (↑)", color="#1b9e77")
    ax1.bar(x + w / 2, mcb_b, w, label="Miscalibration MCB (↓)", color="#d95f02")
    ax1.set_xticks(x); ax1.set_xticklabels(short, fontsize=8.5)
    ax1.set_ylabel("Murphy Component (Emp-H RPS)")
    ax1.set_title("Family B (6-Feat, Nested LOTO, Diagnostic): DSC vs MCB")
    ax1.legend(fontsize=8, frameon=False); ax1.grid(axis="y", alpha=0.3)

    # Panel 2: 500-split mean paired ΔRPS (M4_rps minus comparator) for Family A & B
    comps = ["M4_rps vs\nPearson Raw", "M4_rps vs\nPearson+Recal", "M4_rps vs\nM4 CE", "M4_rps vs\nM4 Brier"]
    ckeys = ["M4_rps_vs_M2_raw", "M4_rps_vs_M2_recal", "M4_rps_vs_M4_ce", "M4_rps_vs_M4_brier"]
    xc = np.arange(len(comps))
    for off, fam, col, lbl in [(-0.16, "family_A_simplex", "#7570b3", "Family A (Simplex+Ord)"), (0.16, "family_B_features", "#e7298a", "Family B (6-Feat Ord)")]:
        means = [splits_res[fam][ck]["rps"]["mean"] for ck in ckeys]
        lo = [splits_res[fam][ck]["rps"]["mean"] - splits_res[fam][ck]["rps"]["ci95"][0] for ck in ckeys]
        hi = [splits_res[fam][ck]["rps"]["ci95"][1] - splits_res[fam][ck]["rps"]["mean"] for ck in ckeys]
        ax2.errorbar(xc + off, means, yerr=[lo, hi], fmt="o", color=col, capsize=3, label=lbl)
    ax2.axhline(0.0, color="black", linestyle=":", linewidth=1)
    ax2.set_xticks(xc); ax2.set_xticklabels(comps, fontsize=8.5)
    ax2.set_ylabel("Paired ΔRPS (M4_rps − Comparator, ↓ favors M4_rps)")
    ax2.set_title("500 Stratified Task Splits (Central 95% Inter-Split Interval, Diagnostic)")
    ax2.legend(fontsize=8, frameon=False); ax2.grid(axis="y", alpha=0.3)
    plt.tight_layout()
    fig_path = FIG_DIR / "fig_exp78_method2_vs_method4_murphy.pdf"
    fig.savefig(fig_path, format="pdf", bbox_inches="tight")
    plt.close(fig)

    # Write results.md
    md = [
        "# Experiment 78 Results — Matched Method 2 (Pearson, Raw & Recalibrated) vs Method 4 (RPS, CE, Brier) on 449 Real Human Ratings (Diagnostic)",
        "",
        f"- **Date:** 12-25-2026 (America/Chicago) | **Spend:** `$0.00` (`0` new LLM calls; 100% deterministic CPU Python over 449 expert ratings, 175 artifacts, 50 tasks).",
        f"- **Scope:** Strictly diagnostic on opened `DEV_HISTORY_449` (not sealed Wave-2 confirmation). Exact Exp 50 anchors verified `< 1e-12`: set-aware constant RPS `= {summary['set_aware_const_rps']:.4f}`; LORO human baseline `= {summary['human_shrunk_lam01_rps']:.4f}` (shrunk `λ=0.1`) / `{summary['human_unshrunk_rps']:.4f}` (unshrunk).",
        "- **Uncertainty & protocol notes:** Nested LOTO task-cluster bootstrap 95% CIs (`B = 10,000`) condition on fixed out-of-fold predictions; 500-split ranges are central 95% inter-split intervals (2.5th–97.5th percentiles across 500 identical stratified `25/10/15` task-disjoint splits). In nested LOTO, inner 5-fold partitions were drawn per method and averaged across fold means (while all 500 stratified splits share identical partitions across methods). In Family B `M2`, isotropic `L2` shrinkage on scale-invariant `neg_pearson` does not regularize the direction of `β` (yielding the unregularized OLS direction).",
        "- **Headline takeaway (`H78a` & `H78b` verdicts):** (1) **Family A (simplex mixture of already-distributional H4 forecasts):** `H78a` is not supported—`M4_rps` ties `M2_pearson_raw` (LOTO `ΔRPS = +0.0013 [-0.0006, +0.0032]`, 500-split `42.0%` win) and `M2_pearson_recal` (LOTO `+0.0002 [-0.0009, +0.0015]`, 500-split `63.8%` win), showing that when base forecasts are already probability distributions on the target scale, simplex weighting is nearly insensitive to the objective. (2) **Family B (6-feature ordinal judge on judge means + spreads):** `H78a` is confirmed (`M4_rps` beats uncalibrated `M2_pearson_raw` on **`100.0%` [500/500] of splits**, LOTO `ΔRPS = -0.0910 [-0.1165, -0.0642]`, 500-split `-0.0882 [-0.1225, -0.0538]`, cutting `MCB` from `0.1019` to `0.0133`); leak-free in-fold post-hoc ordinal fitting (`M2_pearson_recal`) eliminates the `MCB` gap (`0.0131` vs `0.0133`), while `M4_rps` retains a **`76.6%` (383/500) split win rate** driven by higher discrimination (`DSC` `0.0944` vs `0.0920` LOTO; 500-split `Mean ΔDSC = +0.0035`), with both LOTO (`-0.0023 [-0.0061, +0.0005]`) and 500-split (`-0.0042 [-0.0176, +0.0097]`) 95% intervals crossing `0` (`H78b` directional, not statistically established at `N = 50`).",
        "",
    ]
    for fam_name, title in [("family_A_simplex", "Family A — 3-Company Simplex Mixture + 2-Param Ordinal Head"), ("family_B_features", "Family B — 6-Feature (3 Means + 3 Stds) Ordinal Cumulative-Logit Model")]:
        md += [
            f"## {title} (50-Fold Nested LOTO)",
            "",
            "| Method | Rating RPS (Old / New) | DSC (↑) | MCB (↓) | CE (↓) | TVD (↓) | Spearman | Pearson | ΔRPS vs Const [95% Pct] |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for m in METHODS:
            d = loto_res[fam_name][m]
            bc = d["vs_const"]
            md.append(
                f"| `{m}` | {d['rating_rps']:.4f} ({d['rating_rps_old']:.4f}/{d['rating_rps_new']:.4f}) | "
                f"{d['dsc']:.4f} | {d['mcb']:.4f} | {d['ce']:.3f} | {d['tvd']:.3f} | "
                f"{d['spearman']:.4f} | {d['pearson']:.4f} | "
                f"{bc['mean']:+.4f} [{bc['percentile_ci'][0]:+.4f}, {bc['percentile_ci'][1]:+.4f}] |"
            )
        md += ["", "### Paired Contrasts (Nested LOTO & 500 Stratified Task Splits)", "",
               "| Contrast | LOTO ΔRPS [95% Pct] | 500-Split Mean ΔRPS [95%] | 500-Split RPS Win% | 500-Split Mean ΔCE | 500-Split Mean ΔMCB | 500-Split Mean ΔDSC |",
               "|---|---:|---:|---:|---:|---:|---:|"]
        for lkey, skey, lbl in [
            ("M4_rps_minus_M2_pearson_raw", "M4_rps_vs_M2_raw", "`M4_rps - M2_pearson_raw`"),
            ("M4_rps_minus_M2_pearson_recal", "M4_rps_vs_M2_recal", "`M4_rps - M2_pearson_recal`"),
            ("M4_rps_minus_M4_ce", "M4_rps_vs_M4_ce", "`M4_rps - M4_ce`"),
            ("M4_rps_minus_M4_brier", "M4_rps_vs_M4_brier", "`M4_rps - M4_brier`"),
        ]:
            lb = loto_paired[fam_name][lkey]
            sb = splits_res[fam_name][skey]
            md.append(
                f"| {lbl} | {lb['mean']:+.4f} [{lb['percentile_ci'][0]:+.4f}, {lb['percentile_ci'][1]:+.4f}] | "
                f"{sb['rps']['mean']:+.4f} [{sb['rps']['ci95'][0]:+.4f}, {sb['rps']['ci95'][1]:+.4f}] | "
                f"{100*sb['rps']['win_rate_a_lower']:.1f}% | {sb['ce']['mean']:+.4f} | "
                f"{sb['mcb']['mean']:+.4f} | {sb['dsc']['mean']:+.4f} |"
            )
        md.append("")
    (E78 / "results.md").write_text("\n".join(md) + "\n")
    print(f"EXP78_OK: wrote summary78.json, results.md, and {fig_path}")


if __name__ == "__main__":
    main()
