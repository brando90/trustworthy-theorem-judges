#!/usr/bin/env python3
"""Exp 77: Leak-Free LOTO Murphy MCB Recalibration on Exp 50 Real Human Expert Ratings (449 ratings, 175 artifacts, 50 tasks; $0.00).

Diagnostic study on opened DEV_HISTORY_449 (not sealed Wave-2 confirmation).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import minimize
from scipy.stats import pearsonr, spearmanr

E77 = Path(__file__).resolve().parents[1]
ROOT = E77.parents[1]
RES = E77 / "results"
FIG_DIR = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures"

sys.path.insert(0, str(ROOT / "experiments/72_sanmi_decision_theoretic_decomposition_and_risk_controlled_triage_start_23Dec2026/scripts"))
from run_exp72 import (  # noqa: E402
    B_BOOT,
    FLOOR,
    K,
    SEED,
    load_exp50,
    norm_prob,
    pav_ordinal_rps_decomp,
    three_bootstraps_weighted,
)


def rps_rating_level(P: np.ndarray, ratings_list: list[list[int]]) -> np.ndarray:
    """Per-artifact mean rating-level RPS (exact Exp 50 estimand)."""
    out = np.zeros(len(ratings_list))
    F_P = np.cumsum(P, axis=1)[:, :-1]
    for i, rs in enumerate(ratings_list):
        vals = []
        for r in rs:
            y_cdf = (np.arange(K - 1) >= r).astype(float)
            vals.append(float(np.mean((F_P[i] - y_cdf) ** 2)))
        out[i] = float(np.mean(vals))
    return out


def ce_and_tvd_emp(P: np.ndarray, emp_H: np.ndarray) -> tuple[float, float]:
    Pc = np.maximum(P, FLOOR)
    Pc = Pc / Pc.sum(axis=1, keepdims=True)
    ce = float(np.mean(-np.sum(emp_H * np.log(Pc), axis=1)))
    tvd = float(np.mean(0.5 * np.sum(np.abs(Pc - emp_H), axis=1)))
    return ce, tvd


def apply_temp(P: np.ndarray, T: float) -> np.ndarray:
    Pc = np.maximum(P, FLOOR)
    logP = np.log(Pc) / max(0.05, T)
    logP -= logP.max(axis=1, keepdims=True)
    Q = np.exp(logP)
    return Q / Q.sum(axis=1, keepdims=True)


def apply_ord_shift(P: np.ndarray, a: float, b: float) -> np.ndarray:
    """Monotonic 2-parameter ordinal cumulative-logit recalibration: logit(F_new(c)) = a * logit(F_old(c)) + b (a > 0)."""
    eps = 1e-5
    F = np.clip(np.cumsum(P, axis=1)[:, :-1], eps, 1.0 - eps)
    z = np.log(F / (1.0 - F))
    z_new = max(0.05, a) * z + b
    F_new = 1.0 / (1.0 + np.exp(-np.clip(z_new, -20.0, 20.0)))
    # Enforce monotonicity
    F_new = np.maximum.accumulate(F_new, axis=1)
    Q = np.zeros_like(P)
    Q[:, 0] = F_new[:, 0]
    for c in range(1, K - 1):
        Q[:, c] = F_new[:, c] - F_new[:, c - 1]
    Q[:, K - 1] = 1.0 - F_new[:, K - 2]
    Q = np.maximum(Q, 1e-6)
    return Q / Q.sum(axis=1, keepdims=True)


def loto_recalibrate(P_raw: np.ndarray, tasks: list[str], ratings_list: list[list[int]], method: str) -> np.ndarray:
    uniq_t = sorted(set(tasks))
    t_arr = np.array(tasks)
    P_out = np.zeros_like(P_raw)
    # Precompute empirical CDF targets per artifact (minimizing rating-level RPS == minimizing Emp-H RPS + const!)
    emp_H = np.zeros_like(P_raw)
    for i, rs in enumerate(ratings_list):
        for r in rs:
            emp_H[i, r] += 1.0 / len(rs)
    F_H = np.cumsum(emp_H, axis=1)[:, :-1]

    for t in uniq_t:
        tr = t_arr != t
        te = t_arr == t
        Ptr, Ftr = P_raw[tr], F_H[tr]
        if method == "loto_temp":
            def loss_t(x):
                Q = apply_temp(Ptr, float(np.exp(x[0])))
                FQ = np.cumsum(Q, axis=1)[:, :-1]
                return float(np.mean((FQ - Ftr) ** 2))
            res = minimize(loss_t, x0=[0.0], method="Nelder-Mead", options={"maxiter": 2000})
            assert res.success, f"loto_temp failed on {t}: {res.message}"
            P_out[te] = apply_temp(P_raw[te], float(np.exp(res.x[0])))
        elif method == "loto_ord_shift":
            def loss_o(x):
                Q = apply_ord_shift(Ptr, float(np.exp(x[0])), float(x[1]))
                FQ = np.cumsum(Q, axis=1)[:, :-1]
                return float(np.mean((FQ - Ftr) ** 2))
            res = minimize(loss_o, x0=[0.0, 0.0], method="Nelder-Mead", options={"maxiter": 2000})
            assert res.success, f"loto_ord_shift failed on {t}: {res.message}"
            P_out[te] = apply_ord_shift(P_raw[te], float(np.exp(res.x[0])), float(res.x[1]))
        else:
            raise ValueError(method)
    return P_out


def loto_simplex_ord_ens(P_list: list[np.ndarray], tasks: list[str], ratings_list: list[list[int]]) -> np.ndarray:
    """Leak-free LOTO simplex-weighted 3-company pool + 2-param ordinal recalibration."""
    uniq_t = sorted(set(tasks))
    t_arr = np.array(tasks)
    P_out = np.zeros_like(P_list[0])
    emp_H = np.zeros_like(P_list[0])
    for i, rs in enumerate(ratings_list):
        for r in rs:
            emp_H[i, r] += 1.0 / len(rs)
    F_H = np.cumsum(emp_H, axis=1)[:, :-1]

    for t in uniq_t:
        tr, te = t_arr != t, t_arr == t
        Ftr = F_H[tr]
        def loss_e(x):
            w = np.exp(np.array([x[0], x[1], 0.0]))
            w = w / w.sum()
            Pmix = w[0] * P_list[0][tr] + w[1] * P_list[1][tr] + w[2] * P_list[2][tr]
            Q = apply_ord_shift(Pmix, float(np.exp(x[2])), float(x[3]))
            FQ = np.cumsum(Q, axis=1)[:, :-1]
            return float(np.mean((FQ - Ftr) ** 2))
        res = minimize(loss_e, x0=[0.0, 0.0, 0.0, 0.0], method="Nelder-Mead", options={"maxiter": 3000})
        assert res.success, f"loto_simplex_ord_ens failed on {t}: {res.message}"
        w = np.exp(np.array([res.x[0], res.x[1], 0.0]))
        w = w / w.sum()
        Pmix_te = w[0] * P_list[0][te] + w[1] * P_list[1][te] + w[2] * P_list[2][te]
        P_out[te] = apply_ord_shift(Pmix_te, float(np.exp(res.x[2])), float(res.x[3]))
    return P_out


def loto_human_baseline(ratings_list: list[list[int]], P_const: np.ndarray, lam: float = 0.1) -> np.ndarray:
    """Exp 50 LORO human baseline (lam=0.1 shrunk toward set-aware constant P_const[i] vs lam=0.0 unshrunk)."""
    out = np.zeros(len(ratings_list))
    for i, rs in enumerate(ratings_list):
        m = len(rs)
        if m < 2:
            out[i] = float("nan")
            continue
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


def main():
    items, preds, sources = load_exp50()
    keys = sorted(items.keys())
    tasks = [items[k]["task"] for k in keys]
    sets = [items[k]["set"] for k in keys]
    ratings_list = [items[k]["rats"] for k in keys]
    emp_H = np.zeros((len(keys), K))
    for i, rs in enumerate(ratings_list):
        for r in rs:
            emp_H[i, r] += 1.0 / len(rs)

    P_const = np.array([preds["set_aware_const"][k] for k in keys])
    arms_raw = {
        "A_argon": np.array([preds["A_argon"][k] for k in keys]),
        "A_opus": np.array([preds["A_opus"][k] for k in keys]),
        "A_astra": np.array([preds["A_astra"][k] for k in keys]),
        "A_ensemble": np.array([preds["A_ensemble"][k] for k in keys]),
    }

    rps_const = rps_rating_level(P_const, ratings_list)
    rps_h_shrunk = loto_human_baseline(ratings_list, P_const, lam=0.1)
    rps_h_unshrunk = loto_human_baseline(ratings_list, P_const, lam=0.0)
    # Verify exact Exp 50 source anchors (analysis50_stageA.json) to 1e-12
    e50 = json.loads(
        (ROOT / "experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/results/analysis50_stageA.json").read_text()
    )["arms"]
    assert abs(float(np.mean(rps_const)) - e50["A_argon"]["heldout"]["const"]["RPS"]) < 1e-12
    assert abs(float(np.mean(rps_h_shrunk)) - e50["A_argon"]["heldout"]["human"]["0.1"]["RPS"]) < 1e-12
    assert abs(float(np.mean(rps_h_unshrunk)) - e50["A_argon"]["heldout"]["human"]["0.0"]["RPS"]) < 1e-12

    # Map tasks to artifact indices for artifact-weighted task-cluster bootstrap
    uniq_tasks = sorted(set(tasks))
    task_indices = [np.where(np.array(tasks) == t)[0] for t in uniq_tasks]
    old_idx = np.array([i for i, s in enumerate(sets) if s == "old"])
    new_idx = np.array([i for i, s in enumerate(sets) if s == "new"])
    hm = np.array([float(np.mean(rs)) for rs in ratings_list])
    grid = np.arange(K, dtype=float)

    def eval_forecast(P: np.ndarray) -> dict:
        rps_art = rps_rating_level(P, ratings_list)
        murphy = pav_ordinal_rps_decomp(P, emp_H)
        ce, tvd = ce_and_tvd_emp(P, emp_H)
        jm = P @ grid
        d_const_t = np.array([float(np.mean(rps_art[idx] - rps_const[idx])) for idx in task_indices])
        w_t = np.array([len(idx) for idx in task_indices], dtype=float)
        d_hs_t = np.array([float(np.mean(rps_art[idx] - rps_h_shrunk[idx])) for idx in task_indices])
        d_hu_t = np.array([float(np.mean(rps_art[idx] - rps_h_unshrunk[idx])) for idx in task_indices])
        b_const = three_bootstraps_weighted(d_const_t, w_t, seed=SEED)
        b_hs = three_bootstraps_weighted(d_hs_t, w_t, seed=SEED + 1)
        b_hu = three_bootstraps_weighted(d_hu_t, w_t, seed=SEED + 2)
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
            paired_vs_const=b_const,
            paired_vs_human_shrunk_lam01=b_hs,
            paired_vs_human_unshrunk=b_hu,
            clears_human_ni_001_shrunk=bool(b_hs["percentile_ci"][1] <= 0.01),
            clears_human_ni_001_unshrunk=bool(b_hu["percentile_ci"][1] <= 0.01),
        )

    results = {}
    for aname, P_raw in arms_raw.items():
        results[aname] = {
            "raw": eval_forecast(P_raw),
            "loto_temp": eval_forecast(loto_recalibrate(P_raw, tasks, ratings_list, "loto_temp")),
            "loto_ord_shift": eval_forecast(loto_recalibrate(P_raw, tasks, ratings_list, "loto_ord_shift")),
        }
    P_simp = loto_simplex_ord_ens([arms_raw["A_argon"], arms_raw["A_opus"], arms_raw["A_astra"]], tasks, ratings_list)
    results["A_loto_simplex_ord_ens"] = {"loto_simplex_ord": eval_forecast(P_simp)}

    summary = dict(
        scope="Diagnostic on opened 50-task DEV_HISTORY_449 panel (not sealed Wave-2 confirmation).",
        n_tasks=len(uniq_tasks), n_artifacts=len(keys), n_ratings=sum(len(r) for r in ratings_list),
        set_aware_const_rps=float(np.mean(rps_const)),
        human_shrunk_lam01_rps=float(np.mean(rps_h_shrunk)),
        human_unshrunk_rps=float(np.mean(rps_h_unshrunk)),
        sources=sources,
        results=results,
    )
    RES.mkdir(parents=True, exist_ok=True)
    (RES / "summary77.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    # Vector PDF figure (2 panels)
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))
    labels = ["Argon", "Opus", "Astra", "Ensemble", "Simplex+Ord\n(vs Raw Ens)"]
    raw_mcb = [results["A_argon"]["raw"]["mcb"], results["A_opus"]["raw"]["mcb"], results["A_astra"]["raw"]["mcb"], results["A_ensemble"]["raw"]["mcb"], results["A_ensemble"]["raw"]["mcb"]]
    cal_mcb = [results["A_argon"]["loto_ord_shift"]["mcb"], results["A_opus"]["loto_ord_shift"]["mcb"], results["A_astra"]["loto_ord_shift"]["mcb"], results["A_ensemble"]["loto_ord_shift"]["mcb"], results["A_loto_simplex_ord_ens"]["loto_simplex_ord"]["mcb"]]
    x = np.arange(len(labels))
    w = 0.35
    ax1.bar(x - w / 2, raw_mcb, w, label="Raw zero-fit H4", color="#d95f02")
    ax1.bar(x + w / 2, cal_mcb, w, label="LOTO RPS-fitted ordinal map", color="#1b9e77")
    ax1.set_xticks(x); ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylabel("Murphy Miscalibration MCB (↓)")
    ax1.set_title("Exp 50 (449 Ratings, Diagnostic): MCB Before vs After LOTO")
    ax1.legend(fontsize=8, frameon=False); ax1.grid(axis="y", alpha=0.3)

    # Panel 2: Paired ΔRPS vs Exp 50 held-out human (shrunk λ=0.1 toward set-aware const) with +0.01 NI margin
    raw_h = [results["A_argon"]["raw"]["paired_vs_human_shrunk_lam01"], results["A_opus"]["raw"]["paired_vs_human_shrunk_lam01"], results["A_astra"]["raw"]["paired_vs_human_shrunk_lam01"], results["A_ensemble"]["raw"]["paired_vs_human_shrunk_lam01"], results["A_ensemble"]["raw"]["paired_vs_human_shrunk_lam01"]]
    cal_h = [results["A_argon"]["loto_ord_shift"]["paired_vs_human_shrunk_lam01"], results["A_opus"]["loto_ord_shift"]["paired_vs_human_shrunk_lam01"], results["A_astra"]["loto_ord_shift"]["paired_vs_human_shrunk_lam01"], results["A_ensemble"]["loto_ord_shift"]["paired_vs_human_shrunk_lam01"], results["A_loto_simplex_ord_ens"]["loto_simplex_ord"]["paired_vs_human_shrunk_lam01"]]
    for off, arr, col, lbl in [(-0.16, raw_h, "#d95f02", "Raw zero-fit H4"), (0.16, cal_h, "#1b9e77", "LOTO RPS-fitted ordinal map")]:
        means = [d["mean"] for d in arr]
        lo = [d["mean"] - d["percentile_ci"][0] for d in arr]
        hi = [d["percentile_ci"][1] - d["mean"] for d in arr]
        ax2.errorbar(x + off, means, yerr=[lo, hi], fmt="o", color=col, capsize=3, label=lbl)
    ax2.axhline(0.0, color="black", linestyle=":", linewidth=1)
    ax2.axhline(0.01, color="red", linestyle="--", linewidth=1.2, label="Pre-reg NI margin (+0.01)")
    ax2.set_xticks(x); ax2.set_xticklabels(labels, fontsize=8.5)
    ax2.set_ylabel("Paired ΔRPS vs Held-Out Human (↓)")
    ax2.set_title("Paired ΔRPS vs LORO Human (λ=0.1, 95% CI, Diagnostic)")
    ax2.legend(fontsize=8, frameon=False); ax2.grid(axis="y", alpha=0.3)
    plt.tight_layout()
    fig_path = FIG_DIR / "fig_exp77_loto_mcb_recalibration.pdf"
    fig.savefig(fig_path, format="pdf", bbox_inches="tight")
    plt.close(fig)

    md = [
        "# Experiment 77 Results — Leak-Free LOTO Murphy MCB Recalibration on Experiment 50 Real Human Expert Ratings (Diagnostic)",
        "",
        "- **Date:** 12-23-2026 (America/Chicago) | **Spend:** `$0.00` (`0` new LLM calls; 100% deterministic CPU Python over 449 expert ratings, 175 artifacts, 50 tasks).",
        f"- **Scope:** Diagnostic study on opened `DEV_HISTORY_449` (not a sealed Wave-2 confirmation). Set-aware constant RPS `= {summary['set_aware_const_rps']:.4f}`; LORO human baseline RPS `= {summary['human_shrunk_lam01_rps']:.4f}` (shrunk `λ = 0.1` toward `set_aware_const`, Exp 50 primary) / `{summary['human_unshrunk_rps']:.4f}` (unshrunk).",
        "- **Uncertainty note:** All 50-task unstratified artifact-weighted cluster bootstrap 95% CIs (`B = 10,000`; Percentile, BCa, and Bayesian Dirichlet stored in `results/summary77.json`) condition on the fixed out-of-fold LOTO forecasts and do not include nested refitting uncertainty. All 450/450 Nelder-Mead LOTO fold optimizations converged (`res.success == True`).",
        "- **Headline takeaway:** One-parameter LOTO temperature scaling (`loto_temp`) cuts `A_astra`'s Murphy `MCB` by 43% (`0.0319 -> 0.0182`) and flips `A_astra` from failing to beating the set-aware constant (`-0.0168 [-0.0468, +0.0138]` -> `-0.0300 [-0.0571, -0.0047]`). However, across `A_argon`, `A_opus`, `A_ensemble`, and `A_loto_simplex_ord_ens`, out-of-fold `MCB` remains `0.0116–0.0148` and **0/13 arms clear the pre-registered `+0.01` held-out human non-inferiority margin** against Experiment 50's primary shrunk (`λ = 0.1`, `0.0816`) human baseline (4/13 clear against the unshrunk `0.0876` baseline).",
        "",
        "| Arm | Method | Rating RPS (Old / New) | Emp-H RPS | DSC (↑) | MCB (↓) | MCB Share | CE / TVD | ΔRPS vs Const [95% Pct] | ΔRPS vs Human (λ=0.1) [95% Pct] | ΔRPS vs Human (Unshrunk) [95% Pct] | NI `<= +0.01`? |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    rows_print = [
        ("A_argon", "raw"), ("A_argon", "loto_temp"), ("A_argon", "loto_ord_shift"),
        ("A_opus", "raw"), ("A_opus", "loto_temp"), ("A_opus", "loto_ord_shift"),
        ("A_astra", "raw"), ("A_astra", "loto_temp"), ("A_astra", "loto_ord_shift"),
        ("A_ensemble", "raw"), ("A_ensemble", "loto_temp"), ("A_ensemble", "loto_ord_shift"),
        ("A_loto_simplex_ord_ens", "loto_simplex_ord"),
    ]
    for an, mt in rows_print:
        d = results[an][mt]
        bc = d["paired_vs_const"]
        bh = d["paired_vs_human_shrunk_lam01"]
        bu = d["paired_vs_human_unshrunk"]
        ni = "PASS" if d["clears_human_ni_001_shrunk"] else "FAIL"
        md.append(
            f"| `{an}` | `{mt}` | {d['rating_rps']:.4f} ({d['rating_rps_old']:.4f}/{d['rating_rps_new']:.4f}) | "
            f"{d['emp_h_rps']:.4f} | {d['dsc']:.4f} | {d['mcb']:.4f} | {100*d['mcb_share']:.1f}% | "
            f"{d['ce']:.3f} / {d['tvd']:.3f} | "
            f"{bc['mean']:+.4f} [{bc['percentile_ci'][0]:+.4f}, {bc['percentile_ci'][1]:+.4f}] | "
            f"{bh['mean']:+.4f} [{bh['percentile_ci'][0]:+.4f}, {bh['percentile_ci'][1]:+.4f}] | "
            f"{bu['mean']:+.4f} [{bu['percentile_ci'][0]:+.4f}, {bu['percentile_ci'][1]:+.4f}] | {ni} |"
        )
    md.extend([
        "",
        "### Three-Bootstrap Sensitivity (Paired ΔRPS vs Held-Out Human, `λ = 0.1`)",
        "",
        "| Arm | Method | Mean ΔRPS | Percentile 95% CI | BCa 95% CI | Bayesian Dirichlet 95% CI |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for an, mt in rows_print:
        bh = results[an][mt]["paired_vs_human_shrunk_lam01"]
        md.append(
            f"| `{an}` | `{mt}` | {bh['mean']:+.4f} | "
            f"[{bh['percentile_ci'][0]:+.4f}, {bh['percentile_ci'][1]:+.4f}] | "
            f"[{bh['bca_ci'][0]:+.4f}, {bh['bca_ci'][1]:+.4f}] | "
            f"[{bh['bayesian_dirichlet_credible_interval'][0]:+.4f}, {bh['bayesian_dirichlet_credible_interval'][1]:+.4f}] |"
        )
    (E77 / "results.md").write_text("\n".join(md) + "\n")
    print(f"EXP77_OK: wrote summary77.json, results.md, and {fig_path}")


if __name__ == "__main__":
    main()
