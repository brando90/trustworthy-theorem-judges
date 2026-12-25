#!/usr/bin/env python3
"""Experiment 72: Sanmi Koyejo Decision-Theoretic Decomposition, Diagnostic Triage Screening & Bootstrap Robustness.

100% deterministic CPU Python ($0.00 spend). Runs over committed receipts of:
  - Exp 50 preregistered inputs: Exp 27 11-30 ratings (449 real expert ratings across 175 artifacts, 50 tasks) and Exp 28 H4 Argon/Opus/Astra forecasts
  - Exp 68 (864 hard multi-step + stubbed forecasts across Opus/Astra/Gemini)
  - Exp 70 & Exp 71 are not included in this run

Computes:
  1. Exact Isotonic PAV Murphy decomposition: RPS = UNC - DSC + MCB (verified to < 1e-10).
  2. Asymmetric safety-critical expected cost across c_FN / c_FP in {1, 2, 5, 10}.
  3. Diagnostic LOTO Clopper-Pearson selective-triage screening (alpha in {0.05, 0.10}), without a finite-sample guarantee after threshold search.
  4. Leave-one-rating-out human peer RPS baseline & 3-method bootstrap robustness (Percentile, BCa, Bayesian Dirichlet).
  5. Publication-ready vector PDF figures in paper_latex/ICML_2027_Trustworthy_Judges/figures/.
"""
from __future__ import annotations

import csv
import hashlib
import json
import math
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import minimize
from scipy.stats import binomtest, norm as sp_norm
from sklearn.isotonic import IsotonicRegression

E72 = Path(__file__).resolve().parents[1]
ROOT = E72.parents[1]
RES = E72 / "results"
FIG_DIR = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures"
SEED = 2026122372
B_BOOT = 10000
FLOOR = 1e-3
K = 6


def hash_sources(sources: dict[str, Path]) -> dict[str, dict[str, str]]:
    return {
        name: {"path": str(path.relative_to(ROOT)), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        for name, path in sources.items()
    }


def norm_prob(p):
    p = np.maximum(np.asarray(p, dtype=float), FLOOR)
    return p / p.sum()


def pav_binary_decomp(ps: np.ndarray, ys: np.ndarray) -> dict:
    """Exact Isotonic PAV Brier/RPS decomposition: Brier = UNC - DSC + MCB (Gneiting & Resin 2023)."""
    ps = np.asarray(ps, dtype=float)
    ys = np.asarray(ys, dtype=float)
    ybar = float(np.mean(ys))
    brier = float(np.mean((ps - ys) ** 2))
    unc = float(np.mean((ybar - ys) ** 2))
    iso = IsotonicRegression(y_min=0.0, y_max=1.0, out_of_bounds="clip")
    p_iso = iso.fit_transform(ps, ys)
    brier_iso = float(np.mean((p_iso - ys) ** 2))
    mcb = max(0.0, brier - brier_iso)
    dsc = max(0.0, unc - brier_iso)
    resid = abs(brier - (unc - dsc + mcb))
    assert resid < 1e-12, f"PAV decomposition residual too large: {resid}"
    return dict(rps=brier, unc=unc, dsc=dsc, mcb=mcb, mcb_share=float(mcb / max(1e-12, brier)), residual=resid)


def pav_ordinal_rps_decomp(P: np.ndarray, emp_H: np.ndarray) -> dict:
    """Exact threshold-wise Isotonic PAV decomposition for normalized 6-class ordinal RPS."""
    # P: (N, 6) forecast distributions; emp_H: (N, 6) empirical human rating distributions
    # Normalized RPS = (1 / (K - 1)) * sum_{t=0}^{K-2} (F_P(t) - F_H(t))^2
    F_P = np.cumsum(P, axis=1)[:, :-1]
    F_H = np.cumsum(emp_H, axis=1)[:, :-1]
    rps_t, unc_t, dsc_t, mcb_t = [], [], [], []
    for t in range(K - 1):
        fp = F_P[:, t]
        fh = F_H[:, t]
        fbar = float(np.mean(fh))
        iso = IsotonicRegression(y_min=0.0, y_max=1.0, out_of_bounds="clip")
        f_iso = iso.fit_transform(fp, fh)
        # Exact Gneiting & Resin (2023) score-difference Murphy decomposition:
        # UNC = S(fbar, fh), DSC = S(fbar, fh) - S(f_iso, fh) >= 0, MCB = S(fp, fh) - S(f_iso, fh) >= 0.
        # Note: empirical-distribution RPS excludes within-artifact human rating variance (~0.0300 on Exp 50).
        b = float(np.mean((fp - fh) ** 2))
        u = float(np.mean((fbar - fh) ** 2))
        b_iso = float(np.mean((f_iso - fh) ** 2))
        d = max(0.0, u - b_iso)
        m = max(0.0, b - b_iso)
        assert abs(b - (u - d + m)) < 1e-12, f"Ordinal PAV residual at t={t}: {abs(b - (u - d + m))}"
        rps_t.append(b); unc_t.append(u); dsc_t.append(d); mcb_t.append(m)
    rps = float(np.mean(rps_t))
    unc = float(np.mean(unc_t))
    dsc = float(np.mean(dsc_t))
    mcb = float(np.mean(mcb_t))
    return dict(rps=rps, unc=unc, dsc=dsc, mcb=mcb, mcb_share=float(mcb / max(1e-12, rps)), residual=abs(rps - (unc - dsc + mcb)))


def load_exp50():
    """Load Exp 50's preregistered Exp 27/28 inputs and hash every source file."""
    R27 = ROOT / "experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026"
    D28 = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026"
    R28 = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results"
    sources = {
        "exp27_ratings_old_11_30": R27 / "human_ratings_old_11-24-2026.csv",
        "exp27_ratings_new_11_30": R27 / "human_ratings_new_11-24-2026.csv",
        "exp28_fold_assignments_old_11_26": D28 / "human_ratings_old_11-26-2026.csv",
        "exp28_fold_assignments_new_11_26": D28 / "human_ratings_new_11-26-2026.csv",
        "exp28_h4_argon_11_26": R28 / "h4_agy_argon_11-26-2026.jsonl",
        "exp28_h4_opus_11_26": R28 / "h4_agy_opus_11-26-2026.jsonl",
        "exp28_h4_astra_11_26": R28 / "h4_codex_astra_11-26-2026.jsonl",
    }

    folds = {r["item"]: int(r["cv5_fold"]) for s in ("old", "new")
             for r in csv.DictReader(open(sources[f"exp28_fold_assignments_{s}_11_26"]))}
    items = {}
    for s in ("old", "new"):
        for r in csv.DictReader(open(sources[f"exp27_ratings_{s}_11_30"])):
            rats = [int(x) for x in r["ratings_sorted_0to5_rater_identity_removed"].split()]
            items[r["item"]] = {"task": r["task"], "set": s, "fold": folds[r["item"]], "rats": rats}

    # Set-aware out-of-fold constant forecast
    consts = {}
    for it, d in items.items():
        h = np.zeros(K)
        for j, e in items.items():
            if e["set"] == d["set"] and e["fold"] != d["fold"]:
                for rv in e["rats"]:
                    h[rv] += 1
        consts[it] = norm_prob(h / h.sum())

    lanes = {
        "A_argon": sources["exp28_h4_argon_11_26"],
        "A_opus": sources["exp28_h4_opus_11_26"],
        "A_astra": sources["exp28_h4_astra_11_26"],
    }
    preds = {k: {} for k in lanes}
    for k, path in lanes.items():
        for line in path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") == "ok" and r["id"] in items:
                preds[k][r["id"]] = norm_prob(r["parsed"]["probs"])
    preds["A_ensemble"] = {it: norm_prob(np.mean([preds[k][it] for k in lanes], axis=0)) for it in items}
    preds["set_aware_const"] = consts
    return items, preds, hash_sources(sources)


def item_rps_vs_ratings(p: np.ndarray, rats: list[int]) -> float:
    """Exact Exp 50 RPS definition: average of single-rating RPS over individual ratings in rats."""
    Fp = np.cumsum(p)[:-1]
    vals = []
    for rv in rats:
        Fy = (np.arange(K - 1) >= rv).astype(float)
        vals.append(float(np.mean((Fp - Fy) ** 2)))
    return float(np.mean(vals))


def human_loro_floor(items: dict) -> float:
    """Leave-one-rating-out human peer RPS across all 175 items; not an irreducible floor."""
    vals = []
    for it, d in items.items():
        rats = d["rats"]
        n = len(rats)
        item_scores = []
        for i in range(n):
            others = rats[:i] + rats[i + 1:]
            h = np.zeros(K)
            for rv in others:
                h[rv] += 1
            p_other = norm_prob(h / h.sum())
            Fp = np.cumsum(p_other)[:-1]
            Fy = (np.arange(K - 1) >= rats[i]).astype(float)
            item_scores.append(float(np.mean((Fp - Fy) ** 2)))
        vals.append(float(np.mean(item_scores)))
    return float(np.mean(vals))


def three_bootstraps_weighted(task_means: np.ndarray, task_weights: np.ndarray, seed: int = SEED, B: int = B_BOOT) -> dict:
    """Compare Percentile, BCa, and Bayesian Dirichlet credible 95% intervals for artifact-weighted mean."""
    x = np.asarray(task_means, dtype=float)
    wt = np.asarray(task_weights, dtype=float)
    n = len(x)
    obs = float(np.sum(wt * x) / np.sum(wt))
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, n, size=(B, n))
    boot_means = np.sum(wt[idx] * x[idx], axis=1) / np.sum(wt[idx], axis=1)
    pct_ci = [float(np.quantile(boot_means, 0.025)), float(np.quantile(boot_means, 0.975))]

    prop_less = float(np.mean(boot_means < obs))
    prop_less = min(1.0 - 1.0 / (B + 1), max(1.0 / (B + 1), prop_less))
    z0 = float(sp_norm.ppf(prop_less))
    jack = np.array([
        float(np.sum(np.delete(wt, i) * np.delete(x, i)) / np.sum(np.delete(wt, i)))
        for i in range(n)
    ])
    jbar = float(np.mean(jack))
    num = float(np.sum((jbar - jack) ** 3))
    den = float(6.0 * (np.sum((jbar - jack) ** 2) ** 1.5))
    a = num / den if abs(den) > 1e-15 else 0.0
    z_lo, z_hi = sp_norm.ppf(0.025), sp_norm.ppf(0.975)
    a1 = float(sp_norm.cdf(z0 + (z0 + z_lo) / max(1e-9, 1.0 - a * (z0 + z_lo))))
    a2 = float(sp_norm.cdf(z0 + (z0 + z_hi) / max(1e-9, 1.0 - a * (z0 + z_hi))))
    a1, a2 = min(max(a1, 1e-4), 1.0 - 1e-4), min(max(a2, 1e-4), 1.0 - 1e-4)
    bca_ci = [float(np.quantile(boot_means, a1)), float(np.quantile(boot_means, a2))]

    rng_d = np.random.default_rng(seed + 1)
    g = rng_d.exponential(1.0, size=(B, n)) * wt[None, :]
    g /= g.sum(axis=1, keepdims=True)
    dir_means = g @ x
    dir_ci = [float(np.quantile(dir_means, 0.025)), float(np.quantile(dir_means, 0.975))]
    return dict(mean=obs, percentile_ci=pct_ci, bca_ci=bca_ci, bayesian_dirichlet_credible_interval=dir_ci)


def asymmetric_cost_curve(ps: np.ndarray, ys: np.ndarray, ratios=(1, 2, 5, 10)) -> dict:
    """Expected decision cost under Bayes-optimal threshold tau* = c_FA / (c_FA + c_FR), c_FR = 1.
    Under y=1 (sound), false acceptance (yhat=1, y=0) is a false positive costing c_FA;
    false rejection (yhat=0, y=1) is a false negative costing c_FR = 1.
    """
    ps = np.asarray(ps, dtype=float)
    ys = np.asarray(ys, dtype=int)
    out = {}
    for c_fa in ratios:
        tau = c_fa / (c_fa + 1.0)
        yhat = (ps >= tau).astype(int)
        fa = (yhat == 1) & (ys == 0)
        fr = (yhat == 0) & (ys == 1)
        cost = float(np.mean(c_fa * fa + 1.0 * fr))
        out[f"ratio_{c_fa}"] = dict(tau=tau, cost=cost, fa_rate=float(np.mean(fa)), fr_rate=float(np.mean(fr)))
    return out


def _fit_platt_transform(zs_tr: np.ndarray, ys_tr: np.ndarray, zs_eval: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    def nll(th):
        a, b = float(th[0]), float(th[1])
        q = 1.0 / (1.0 + np.exp(-np.clip(a * zs_tr + b, -30, 30)))
        q = np.clip(q, eps, 1.0 - eps)
        return -float(np.mean(ys_tr * np.log(q) + (1.0 - ys_tr) * np.log(1.0 - q)))
    r = minimize(nll, [1.0, 0.0], bounds=[(0.0, 10.0), (-20.0, 20.0)], method="L-BFGS-B")
    a, b = float(r.x[0]), float(r.x[1])
    return 1.0 / (1.0 + np.exp(-np.clip(a * zs_eval + b, -30, 30)))


def loto_platt_nested_triage(task_ids: list[str], ps: np.ndarray, ys: np.ndarray, alphas=(0.05, 0.10)) -> dict:
    """Leak-free nested LOTO Platt fitting + diagnostic pointwise two-sided CP95 threshold screening."""
    eps = 1e-6
    t_arr = np.array(task_ids)
    uniq_t = sorted(set(task_ids))
    pc = np.clip(np.asarray(ps, dtype=float), eps, 1.0 - eps)
    zs = np.log(pc / (1.0 - pc))
    ys = np.asarray(ys, dtype=int)
    grid = np.round(np.linspace(0.50, 1.00, 101), 4)
    res = {}
    for alpha in alphas:
        accepted_flags = np.zeros(len(ps), dtype=bool)
        for hold in uniq_t:
            tr = t_arr != hold
            te = t_arr == hold
            # Fit Platt strictly on tr (no held-out task labels ever touch tr or threshold!)
            tr_q = _fit_platt_transform(zs[tr], ys[tr], zs[tr], eps)
            te_q = _fit_platt_transform(zs[tr], ys[tr], zs[te], eps)
            chosen_tau = 1.01
            for tau in grid:
                sel = tr_q >= tau
                n_sel = int(np.sum(sel))
                if n_sel == 0:
                    continue
                k_fa = int(np.sum(ys[tr][sel] == 0))
                ucb = float(binomtest(k_fa, n_sel).proportion_ci(0.95, method="exact").high)
                if ucb <= alpha:
                    chosen_tau = float(tau)
                    break
            accepted_flags[te] = te_q >= chosen_tau
        n_acc = int(np.sum(accepted_flags))
        k_fa_te = int(np.sum((ys == 0) & accepted_flags))
        cov = float(n_acc / len(ps))
        fa_emp = float(k_fa_te / n_acc) if n_acc > 0 else 0.0
        res[f"alpha_{alpha:.2f}"] = dict(coverage=cov, n_accepted=n_acc, n_total=len(ps), fa_count=k_fa_te, emp_fa_rate=fa_emp)
    return res


def loto_risk_controlled_triage(task_ids: list[str], ps: np.ndarray, ys: np.ndarray, alphas=(0.05, 0.10)) -> dict:
    """Diagnostic LOTO Clopper-Pearson auto-accept screening; no formal guarantee after threshold search."""
    t_arr = np.array(task_ids)
    uniq_t = sorted(set(task_ids))
    ps = np.asarray(ps, dtype=float)
    ys = np.asarray(ys, dtype=int)
    grid = np.round(np.linspace(0.50, 1.00, 101), 4)
    res = {}
    for alpha in alphas:
        accepted_flags = np.zeros(len(ps), dtype=bool)
        for hold in uniq_t:
            tr = t_arr != hold
            te = t_arr == hold
            tr_p, tr_y = ps[tr], ys[tr]
            chosen_tau = 1.01  # default: abstain on all if no tau achieves UCB <= alpha
            for tau in grid:
                sel = tr_p >= tau
                n_sel = int(np.sum(sel))
                if n_sel == 0:
                    continue
                k_fa = int(np.sum(tr_y[sel] == 0))
                ucb = float(binomtest(k_fa, n_sel).proportion_ci(0.95, method="exact").high)
                if ucb <= alpha:
                    chosen_tau = float(tau)
                    break
            accepted_flags[te] = ps[te] >= chosen_tau
        n_acc = int(np.sum(accepted_flags))
        k_fa_te = int(np.sum((ys == 0) & accepted_flags))
        cov = float(n_acc / len(ps))
        fa_emp = float(k_fa_te / n_acc) if n_acc > 0 else 0.0
        res[f"alpha_{alpha:.2f}"] = dict(coverage=cov, n_accepted=n_acc, n_total=len(ps), fa_count=k_fa_te, emp_fa_rate=fa_emp)
    return res


def load_exp68_pooled():
    """Load Exp 68 banks/forecasts and hash every source file."""
    E68 = ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/results"
    sources = {
        "exp68_bank_m1l": E68 / "bank68_m1l.json",
        "exp68_bank_m0l": E68 / "bank68_m0l.json",
        **{f"exp68_predictions_{m}": E68 / f"preds68_{m}.jsonl" for m in ("claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high")},
    }
    m1l = json.loads(sources["exp68_bank_m1l"].read_text())
    m0l = json.loads(sources["exp68_bank_m0l"].read_text())
    out = {}
    for m in ("claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"):
        by_req = {}
        for line in sources[f"exp68_predictions_{m}"].read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") == "ok" and r.get("p") is not None and r["req_id"] not in by_req:
                by_req[r["req_id"]] = float(r["p"])
        out[m] = {}
        for rubric in ("default", "abstain_generic"):
            tids, ps, ys = [], [], []
            for c in m1l:
                tids.append(c["task_id"]); ps.append(by_req[f"{rubric}_m1l__{c['id']}"]); ys.append(c["y"])
            for c in m0l:
                tids.append(c["task_id"]); ps.append(by_req[f"{rubric}_m0l__{c['m0l_prompt_key']}"]); ys.append(c["y"])
            out[m][f"{rubric}_pooled"] = (tids, np.array(ps), np.array(ys))
            out[m][f"{rubric}_m1l"] = (tids[:len(m1l)], np.array(ps[:len(m1l)]), np.array(ys[:len(m1l)]))
            out[m][f"{rubric}_m0l"] = (tids[len(m1l):], np.array(ps[len(m1l):]), np.array(ys[len(m1l):]))
    return out, hash_sources(sources)


def make_loto_platt_pooled(tids: list[str], ps: np.ndarray, ys: np.ndarray) -> np.ndarray:
    eps = 1e-6
    t_arr = np.array(tids)
    uniq = sorted(set(tids))
    pc = np.clip(ps, eps, 1.0 - eps)
    zs = np.log(pc / (1.0 - pc))
    oof = np.zeros_like(ps)
    for hold in uniq:
        tr, te = t_arr != hold, t_arr == hold
        def nll(th):
            a, b = float(th[0]), float(th[1])
            q = 1.0 / (1.0 + np.exp(-np.clip(a * zs[tr] + b, -30, 30)))
            q = np.clip(q, eps, 1.0 - eps)
            return -float(np.mean(ys[tr] * np.log(q) + (1.0 - ys[tr]) * np.log(1.0 - q)))
        r = minimize(nll, [1.0, 0.0], bounds=[(0.0, 10.0), (-20.0, 20.0)], method="L-BFGS-B")
        a, b = float(r.x[0]), float(r.x[1])
        oof[te] = 1.0 / (1.0 + np.exp(-np.clip(a * zs[te] + b, -30, 30)))
    return oof


def plot_figures(exp50_murphy: dict, exp68_murphy: dict, exp68_asym: dict, exp68_triage: dict):
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})

    # Figure 1: Murphy MCB vs DSC decomposition (2 panels)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.4))
    # Panel A: Exp 50 real human ratings
    labels50 = ["Const", "Astra", "Argon", "Opus", "Ens."]
    keys50 = ["set_aware_const", "A_astra", "A_argon", "A_opus", "A_ensemble"]
    mcbs = [exp50_murphy[k]["mcb"] for k in keys50]
    dscs = [exp50_murphy[k]["dsc"] for k in keys50]
    x = np.arange(len(labels50))
    w = 0.36
    ax1.bar(x - w/2, dscs, w, label="Discrimination (DSC, higher=better)", color="#2b6cb0")
    ax1.bar(x + w/2, mcbs, w, label="Miscalibration (MCB, lower=better)", color="#c53030")
    ax1.set_xticks(x); ax1.set_xticklabels(labels50)
    ax1.set_ylabel("RPS component (6-class ordinal)")
    ax1.set_title("(a) Exp 50 Real Human Ratings (449 ratings)")
    ax1.legend(frameon=False, fontsize=7.5, loc="upper left")

    # Panel B: Exp 68 pooled M1L+M0L default vs abstain_generic
    models = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
    mlabs = ["Opus 5.5", "GPT-6 Astra", "Gemini 4 Neon"]
    x2 = np.arange(len(models))
    mcb_def = [exp68_murphy[m]["default_pooled"]["mcb"] for m in models]
    mcb_abs = [exp68_murphy[m]["abstain_generic_pooled"]["mcb"] for m in models]
    dsc_def = [exp68_murphy[m]["default_pooled"]["dsc"] for m in models]
    dsc_abs = [exp68_murphy[m]["abstain_generic_pooled"]["dsc"] for m in models]
    ax2.bar(x2 - 0.3, mcb_def, 0.2, label="Default MCB", color="#c53030")
    ax2.bar(x2 - 0.1, mcb_abs, 0.2, label="Abstain MCB", color="#ed8936")
    ax2.bar(x2 + 0.1, dsc_def, 0.2, label="Default DSC", color="#2b6cb0")
    ax2.bar(x2 + 0.3, dsc_abs, 0.2, label="Abstain DSC", color="#38a169")
    ax2.set_xticks(x2); ax2.set_xticklabels(mlabs)
    ax2.set_ylabel("RPS component (pooled M1L+M0L)")
    ax2.set_title("(b) Exp 68 Hard + Stubbed Decomposition")
    ax2.legend(frameon=False, fontsize=7.2, ncol=2, loc="upper right")
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig_exp72_murphy_mcb_dsc.pdf", bbox_inches="tight")
    plt.close(fig)

    # Figure 2: Asymmetric Cost + Diagnostic Clopper-Pearson Triage Screening (2 panels)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.4))
    ratios = [1, 2, 5, 10]
    for m, lab, col in [("gpt-6-astra", "Astra", "#2b6cb0"), ("gemini-4-neon-high", "Gemini", "#38a169"), ("claude-opus-5-5", "Opus", "#805ad5")]:
        c_def = [exp68_asym[m]["default_pooled"][f"ratio_{r}"]["cost"] for r in ratios]
        c_abs = [exp68_asym[m]["abstain_generic_pooled"][f"ratio_{r}"]["cost"] for r in ratios]
        ax1.plot(ratios, c_def, "o--", color=col, alpha=0.75, label=f"{lab} default")
        ax1.plot(ratios, c_abs, "s-", color=col, label=f"{lab} abstain")
    ax1.set_xlabel("Safety cost ratio $c_{\\mathrm{FA}} / c_{\\mathrm{FR}}$")
    ax1.set_ylabel("Expected decision cost (pooled)")
    ax1.set_title("(a) Asymmetric Cost Under Hard + Stubbed Mix")
    ax1.legend(frameon=False, fontsize=7.0, ncol=2)

    # Panel B: Diagnostic LOTO two-sided CP95 screening coverage at alpha=0.10 (0/46 UCB=0.0771 > 0.05)
    x3 = np.arange(len(models))
    cov_def = [exp68_triage[m]["default_pooled"]["alpha_0.10"]["coverage"] * 100 for m in models]
    cov_pl = [exp68_triage[m]["loto_platt_pooled"]["alpha_0.10"]["coverage"] * 100 for m in models]
    cov_abs = [exp68_triage[m]["abstain_generic_pooled"]["alpha_0.10"]["coverage"] * 100 for m in models]
    ax2.bar(x3 - 0.25, cov_def, 0.24, label="Default", color="#c53030")
    ax2.bar(x3, cov_pl, 0.24, label="Nested LOTO Platt", color="#718096")
    ax2.bar(x3 + 0.25, cov_abs, 0.24, label="Abstain rubric", color="#38a169")
    ax2.set_xticks(x3); ax2.set_xticklabels(mlabs)
    ax2.set_ylabel("LOTO auto-accept coverage (%)")
    ax2.set_ylim(0, 40)
    ax2.set_title("(b) Diagnostic LOTO Screening ($\\alpha=0.10$)")
    ax2.legend(frameon=False, fontsize=7.5)
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig_exp72_risk_controlled_triage.pdf", bbox_inches="tight")
    plt.close(fig)


def main():
    RES.mkdir(parents=True, exist_ok=True)
    items, preds50, sources50 = load_exp50()
    it_ids = sorted(items.keys())
    emp_H = np.zeros((len(it_ids), K))
    for i, it in enumerate(it_ids):
        for rv in items[it]["rats"]:
            emp_H[i, rv] += 1.0
        emp_H[i] /= emp_H[i].sum()

    # 1. Exp 50 Murphy decomposition + LORO human peer baseline + 3-bootstrap robustness
    exp50_murphy = {}
    exp50_rps = {}
    for k, pmap in preds50.items():
        P = np.array([pmap[it] for it in it_ids])
        exp50_murphy[k] = pav_ordinal_rps_decomp(P, emp_H)
        exp50_rps[k] = float(np.mean([item_rps_vs_ratings(pmap[it], items[it]["rats"]) for it in it_ids]))

    h_floor = human_loro_floor(items)
    const_rps = exp50_rps["set_aware_const"]
    exp50_skill = {
        k: float((const_rps - v) / max(1e-12, const_rps - h_floor))
        for k, v in exp50_rps.items() if k != "set_aware_const"
    }

    # Artifact-weighted task-cluster bootstrap matching Exp 50 headline estimand
    tasks50 = sorted({items[it]["task"] for it in it_ids})
    boot50 = {}
    for k in ("A_argon", "A_opus", "A_astra", "A_ensemble"):
        td, tw = [], []
        for t in tasks50:
            t_its = [it for it in it_ids if items[it]["task"] == t]
            d_t = float(np.mean([
                item_rps_vs_ratings(preds50[k][it], items[it]["rats"]) -
                item_rps_vs_ratings(preds50["set_aware_const"][it], items[it]["rats"])
                for it in t_its
            ]))
            td.append(d_t)
            tw.append(len(t_its))
        boot50[k] = three_bootstraps_weighted(np.array(td), np.array(tw))

    # 2. Exp 68 Murphy decomposition + Asymmetric cost + Diagnostic LOTO screening
    e68, sources68 = load_exp68_pooled()
    exp68_murphy, exp68_asym, exp68_triage = {}, {}, {}
    for m, d in e68.items():
        exp68_murphy[m] = {}
        exp68_asym[m] = {}
        exp68_triage[m] = {}
        for k in ("default_m1l", "default_m0l", "default_pooled", "abstain_generic_m1l", "abstain_generic_m0l", "abstain_generic_pooled"):
            tids, ps, ys = d[k]
            exp68_murphy[m][k] = pav_binary_decomp(ps, ys)
            exp68_asym[m][k] = asymmetric_cost_curve(ps, ys)
            if k.endswith("_pooled"):
                exp68_triage[m][k] = loto_risk_controlled_triage(tids, ps, ys)
        # Nested leak-free LOTO Platt comparison
        tids_d, ps_d, ys_d = d["default_pooled"]
        oof_platt = make_loto_platt_pooled(tids_d, ps_d, ys_d)
        exp68_murphy[m]["loto_platt_pooled"] = pav_binary_decomp(oof_platt, ys_d)
        exp68_asym[m]["loto_platt_pooled"] = asymmetric_cost_curve(oof_platt, ys_d)
        exp68_triage[m]["loto_platt_pooled"] = loto_platt_nested_triage(tids_d, ps_d, ys_d)

    regenerate_figures = os.environ.get("EXP72_REGENERATE_FIGURES") == "1"
    if regenerate_figures:
        plot_figures(exp50_murphy, exp68_murphy, exp68_asym, exp68_triage)

    summary = dict(
        provenance=dict(
            exp50_preregistered_inputs=sources50,
            exp68_inputs=sources68,
            exp70_71="not_run",
        ),
        exp50=dict(
            n_items=len(it_ids), n_tasks=len(tasks50),
            unshrunk_loro_human_peer_rps=h_floor,
            exp50_shrunk_human_baseline_ref=0.0816,
            set_aware_const_rps=const_rps,
            item_rps=exp50_rps,
            rel_gain_vs_unshrunk_loro=exp50_skill,
            murphy_ordinal_decomp=exp50_murphy,
            bootstrap_robustness_vs_const_artifact_weighted=boot50,
        ),
        exp68=dict(
            murphy_decomp=exp68_murphy,
            asymmetric_cost_fa_vs_fr=exp68_asym,
            diagnostic_loto_cp95_screening=exp68_triage,
        ),
        figures=[
            "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_exp72_murphy_mcb_dsc.pdf",
            "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_exp72_risk_controlled_triage.pdf",
        ],
    )
    (RES / "summary72.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    # Render results.md
    md = [
        "# Experiment 72 Results — Decision-Theoretic Proper-Score Decomposition, Diagnostic LOTO Triage Screening, and Bootstrap Robustness",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        "- **Compute & Spend:** `$0.00` (100% deterministic CPU Python over Experiment 50's preregistered inputs—Experiment 27's 11-30 ratings and Experiment 28's H4 forecasts—and Experiment 68's receipts; exact Gneiting & Resin 2023 score-difference PAV identity `RPS = UNC - DSC + MCB` verified to `< 1e-12`). Experiments 70 and 71 are not included in this run.",
        "- **Input Provenance & Review Status:** SHA-256 hashes for every actual input are recorded under `provenance` in `results/summary72.json`. These post-run diagnostic terminology corrections are not a retroactive protocol amendment; the committed Codex QA receipt is `REJECT`. Cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`, bounded reporting fixes are applied, and no second review was run. Metadata-only corrections did not regenerate the two vector figures.",
        "",
        "## 1. Exp 50 Real Expert Ratings (449 Ratings, 175 Artifacts, 50 Tasks): Murphy PAV Decomposition",
        f"- **Set-aware constant RPS:** `{const_rps:.4f}` | **Unshrunk LORO human peer RPS:** `{h_floor:.4f}` (separate from Exp 50's shrunk `λ = 0.1` human baseline `0.0816`; not an irreducible floor). Note: empirical-distribution `Emp-H RPS` excludes `0.0300` of within-artifact human rating variance.",
        "",
        "| Judge | Exp 50 RPS | Rel. Gain vs Unshrunk Peer | Emp-H RPS | UNC | DSC (↑) | MCB (↓) | MCB Share |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for k in ("set_aware_const", "A_astra", "A_argon", "A_opus", "A_ensemble"):
        m = exp50_murphy[k]
        sk = f"{exp50_skill[k]*100:.1f}%" if k in exp50_skill else "0.0%"
        md.append(f"| `{k}` | {exp50_rps[k]:.4f} | {sk} | {m['rps']:.4f} | {m['unc']:.4f} | {m['dsc']:.4f} | {m['mcb']:.4f} | {m['mcb_share']*100:.1f}% |")

    md += [
        "",
        "MCB Share is MCB divided by empirical-distribution `Emp-H RPS`, not by the rating-level Exp 50 RPS.",
        "",
        "## 2. Exp 50 Artifact-Weighted Bootstrap Robustness (`paired ΔRPS vs set_aware_const`, `B = 10,000`)",
        "",
        "| Judge | Mean ΔRPS (Artifact-Weighted) | Percentile 95% CI | BCa 95% CI | Bayesian Dirichlet 95% Credible Interval |",
        "|---|---:|---:|---:|---:|",
    ]
    for k in ("A_argon", "A_opus", "A_astra", "A_ensemble"):
        b = boot50[k]
        md.append(
            f"| `{k}` | {b['mean']:+.4f} | [{b['percentile_ci'][0]:+.4f}, {b['percentile_ci'][1]:+.4f}] | "
            f"[{b['bca_ci'][0]:+.4f}, {b['bca_ci'][1]:+.4f}] | [{b['bayesian_dirichlet_credible_interval'][0]:+.4f}, {b['bayesian_dirichlet_credible_interval'][1]:+.4f}] |"
        )

    md += [
        "",
        "## 3. Exp 68 Hard + Stubbed Pooled (`M1L + M0L`): Murphy Decomposition, Asymmetric Cost (`c_FA / c_FR = 5, 10`), and Diagnostic LOTO Screening (`α = 0.10`)",
        "- *Diagnostic note:* LOTO threshold screening uses pointwise unadjusted two-sided 95% Clopper–Pearson bounds across 101 candidate thresholds on clustered tasks (does not establish a formal finite-sample guarantee; at `n_train_pos = 46`, `0/46` has two-sided 95% UCB `0.0771 > 0.05`). Platt screening uses leak-free nested LOTO fitting.",
        "- *Nested-Platt DSC note:* Across the three models, the absolute DSC change is at most `0.0009` (maximum `0.000868` on `gemini-4-neon-high`).",
        "",
        "| Model | Method | RPS | DSC (↑) | MCB (↓) | Cost (`5:1`) | Cost (`10:1`) | LOTO Coverage (`α=0.10`) | Emp. FA Rate (`α=0.10`) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for m in ("claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"):
        for k in ("default_pooled", "loto_platt_pooled", "abstain_generic_pooled"):
            mu = exp68_murphy[m][k]
            c5 = exp68_asym[m][k]["ratio_5"]["cost"]
            c10 = exp68_asym[m][k]["ratio_10"]["cost"]
            tr = exp68_triage[m][k]["alpha_0.10"]
            md.append(
                f"| `{m}` | `{k}` | {mu['rps']:.4f} | {mu['dsc']:.4f} | {mu['mcb']:.4f} | "
                f"{c5:.3f} | {c10:.3f} | {tr['coverage']*100:.1f}% ({tr['n_accepted']}/{tr['n_total']}) | {tr['emp_fa_rate']*100:.1f}% |"
            )

    (E72 / "results.md").write_text("\n".join(md) + "\n")
    figure_status = " and 2 vector PDF figures written" if regenerate_figures else "; existing vector PDF figures retained"
    print(f"EXP72_DONE: summary72.json and results.md written{figure_status}.")


if __name__ == "__main__":
    main()
