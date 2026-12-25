#!/usr/bin/env python3
"""Experiment 83 (Amended): Finite-Sample Task-Clustered vs. Naive Artifact-Level Selective Risk Control.

Fixes all 4 Codex QA findings:
  1. Honest Lean scope (5 deterministic algebraic/combinatorial theorems + published Hoeffding-Bentkus UCB).
  2. Exact population-risk miscoverage Pr(R_pop(hat_lam) > alpha) on HighICC_Clustered_100x6 (B=1,000 fresh i.i.d.
     100-task calibration draws evaluated against 20,000-task population risk) SEPARATE from finite-panel
     held-out split exceedance Pr(R_test(hat_lam) > alpha) on Exp50_Human449_Astra and Exp79_VB256_M1equiv_Opus.
  3. Reports select_rate, unconditional mean acceptance (0 on non-selected splits), and conditional acceptance.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import binom

E83 = Path(__file__).resolve().parents[1]
ROOT = E83.parents[1]
RES = E83 / "results"
FIG_OUT = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_exp83_clustered_selective_risk_control.pdf"
SEED = 2026122583
B_SPLITS = 1000
DELTA = 0.05
ALPHAS = [0.05, 0.10, 0.15]
LAMBDA_GRID = [round(0.95 - 0.05 * k, 2) for k in range(19)]


def hb_pvalue(r_hat: float, n: int, alpha: float) -> float:
    if n <= 0 or r_hat >= alpha:
        return 1.0
    eps = 1e-12
    r = max(eps, min(1.0 - eps, r_hat))
    a = max(eps, min(1.0 - eps, alpha))
    kl = r * math.log(r / a) + (1.0 - r) * math.log((1.0 - r) / (1.0 - a))
    p_hoeff = math.exp(-n * max(0.0, kl))
    k = int(math.ceil(n * r_hat - 1e-12))
    p_bent = math.e * float(binom.cdf(k, n, alpha))
    return min(1.0, p_hoeff, p_bent)


def select_threshold_fixed_seq(cal_losses: dict[float, np.ndarray], alpha: float, delta: float) -> float | None:
    best = None
    for lam in LAMBDA_GRID:
        vals = cal_losses[lam]
        if hb_pvalue(float(vals.mean()), len(vals), alpha) <= delta:
            best = lam
        else:
            break
    return best


def eval_finite_panel(items: list[dict], seed: int) -> dict:
    """50/50 task-disjoint split evaluation on finite real panels (reports held-out split exceedance)."""
    tasks = sorted(set(it["task_id"] for it in items))
    n_tasks = len(tasks)
    by_task = {t: [it for it in items if it["task_id"] == t] for t in tasks}
    task_L = {lam: np.array([np.mean([1.0 if (it["score"] >= lam and it["defect"] == 1) else 0.0 for it in by_task[t]]) for t in tasks]) for lam in LAMBDA_GRID}
    art_by_task = {lam: [np.array([1.0 if (it["score"] >= lam and it["defect"] == 1) else 0.0 for it in by_task[t]]) for t in tasks] for lam in LAMBDA_GRID}
    rng = np.random.default_rng(seed)
    n_cal = n_tasks // 2
    out = dict(metric_type="heldout_split_exceedance", n_tasks=n_tasks, n_cal_tasks=n_cal, n_items=len(items), by_alpha={})
    for alpha in ALPHAS:
        cl_exc = cl_sel = na_exc = na_sel = 0
        cl_uncond_acc, cl_cond_acc, na_uncond_acc, na_cond_acc = [], [], [], []
        for _ in range(B_SPLITS):
            perm = rng.permutation(n_tasks)
            cal_idx, te_idx = perm[:n_cal], perm[n_cal:]
            lam_cl = select_threshold_fixed_seq({lam: task_L[lam][cal_idx] for lam in LAMBDA_GRID}, alpha, DELTA)
            if lam_cl is not None:
                cl_sel += 1
                if float(task_L[lam_cl][te_idx].mean()) > alpha + 1e-12:
                    cl_exc += 1
                acc = float(np.mean([1.0 if it["score"] >= lam_cl else 0.0 for ti in te_idx for it in by_task[tasks[ti]]]))
                cl_uncond_acc.append(acc); cl_cond_acc.append(acc)
            else:
                cl_uncond_acc.append(0.0)
            lam_na = select_threshold_fixed_seq({lam: np.concatenate([art_by_task[lam][ti] for ti in cal_idx]) for lam in LAMBDA_GRID}, alpha, DELTA)
            if lam_na is not None:
                na_sel += 1
                if float(task_L[lam_na][te_idx].mean()) > alpha + 1e-12:
                    na_exc += 1
                acc = float(np.mean([1.0 if it["score"] >= lam_na else 0.0 for ti in te_idx for it in by_task[tasks[ti]]]))
                na_uncond_acc.append(acc); na_cond_acc.append(acc)
            else:
                na_uncond_acc.append(0.0)
        out["by_alpha"][f"{alpha:.2f}"] = dict(
            clustered_exceedance=round(cl_exc / B_SPLITS, 4),
            clustered_select_rate=round(cl_sel / B_SPLITS, 4),
            clustered_uncond_accept=round(float(np.mean(cl_uncond_acc)), 4),
            clustered_cond_accept=round(float(np.mean(cl_cond_acc)) if cl_cond_acc else 0.0, 4),
            naive_exceedance=round(na_exc / B_SPLITS, 4),
            naive_select_rate=round(na_sel / B_SPLITS, 4),
            naive_uncond_accept=round(float(np.mean(na_uncond_acc)), 4),
            naive_cond_accept=round(float(np.mean(na_cond_acc)) if na_cond_acc else 0.0, 4),
        )
    return out


def eval_exact_population_dgp(seed: int, n_cal_tasks: int = 100, k_per_task: int = 6, n_pop: int = 20000) -> dict:
    """Exact i.i.d. task-cluster DGP: evaluates Pr(R_pop(hat_lam) > alpha) against 20,000-task population risk."""
    rng_pop = np.random.default_rng(seed + 777)
    def sample_tasks(n_t: int, rng):
        defects = (rng.random(n_t) < 0.20).astype(float)
        base = np.where(defects == 0, rng.normal(0.75, 0.18, n_t), rng.normal(0.55, 0.18, n_t))
        scores = np.clip(base[:, None] + rng.normal(0.0, 0.03, (n_t, k_per_task)), 0.0, 1.0)
        return scores, defects[:, None] * np.ones((1, k_per_task))

    pop_s, pop_d = sample_tasks(n_pop, rng_pop)
    pop_risk = {lam: float(((pop_s >= lam) & (pop_d == 1)).mean()) for lam in LAMBDA_GRID}
    pop_acc = {lam: float((pop_s >= lam).mean()) for lam in LAMBDA_GRID}

    rng = np.random.default_rng(seed)
    out = dict(metric_type="exact_population_miscoverage", n_tasks=n_cal_tasks, n_cal_tasks=n_cal_tasks, n_items=n_cal_tasks * k_per_task, by_alpha={})
    # Pre-draw B_SPLITS independent calibration sets
    cal_sets = [sample_tasks(n_cal_tasks, rng) for _ in range(B_SPLITS)]
    for alpha in ALPHAS:
        cl_viol = cl_sel = na_viol = na_sel = 0
        cl_uncond, cl_cond, na_uncond, na_cond = [], [], [], []
        for s_cal, d_cal in cal_sets:
            cl_L = {lam: ((s_cal >= lam) & (d_cal == 1)).mean(axis=1) for lam in LAMBDA_GRID}
            na_L = {lam: ((s_cal >= lam) & (d_cal == 1)).reshape(-1).astype(float) for lam in LAMBDA_GRID}
            lam_cl = select_threshold_fixed_seq(cl_L, alpha, DELTA)
            if lam_cl is not None:
                cl_sel += 1
                if pop_risk[lam_cl] > alpha + 1e-12:
                    cl_viol += 1
                cl_uncond.append(pop_acc[lam_cl]); cl_cond.append(pop_acc[lam_cl])
            else:
                cl_uncond.append(0.0)
            lam_na = select_threshold_fixed_seq(na_L, alpha, DELTA)
            if lam_na is not None:
                na_sel += 1
                if pop_risk[lam_na] > alpha + 1e-12:
                    na_viol += 1
                na_uncond.append(pop_acc[lam_na]); na_cond.append(pop_acc[lam_na])
            else:
                na_uncond.append(0.0)
        out["by_alpha"][f"{alpha:.2f}"] = dict(
            clustered_miscoverage=round(cl_viol / B_SPLITS, 4),
            clustered_select_rate=round(cl_sel / B_SPLITS, 4),
            clustered_uncond_accept=round(float(np.mean(cl_uncond)), 4),
            clustered_cond_accept=round(float(np.mean(cl_cond)) if cl_cond else 0.0, 4),
            naive_miscoverage=round(na_viol / B_SPLITS, 4),
            naive_select_rate=round(na_sel / B_SPLITS, 4),
            naive_uncond_accept=round(float(np.mean(na_uncond)), 4),
            naive_cond_accept=round(float(np.mean(na_cond)) if na_cond else 0.0, 4),
        )
    return out


def load_exp50_items() -> list[dict]:
    import sys
    sys.path.insert(0, str(ROOT / "experiments/72_sanmi_decision_theoretic_decomposition_and_risk_controlled_triage_start_23Dec2026/scripts"))
    from run_exp72 import load_exp50
    items_d, preds_d, _ = load_exp50()
    out = []
    for k in sorted(items_d.keys()):
        q_astra = preds_d["A_astra"][k]
        score = float(q_astra[4] + q_astra[5])
        mean_h = float(np.mean(items_d[k]["rats"]))
        out.append(dict(task_id=items_d[k]["task"], score=score, defect=1 if mean_h <= 3.0 else 0))
    return out


def load_exp79_items() -> list[dict]:
    bank = json.loads((ROOT / "experiments/79_vb256_cue_free_wrong_program_certified_completeness_start_25Dec2026/results/bank79.json").read_text())
    preds = {}
    for line in (ROOT / "experiments/79_vb256_cue_free_wrong_program_certified_completeness_start_25Dec2026/results/preds79_claude-opus-5-5.jsonl").read_text().splitlines():
        if line.strip():
            r = json.loads(line)
            if r.get("status") == "ok" and r.get("mode") == "M1_equiv":
                preds[r["item_id"]] = float(r["p_sound"])
    return [dict(task_id=it["task_id"], score=preds[it["id"]], defect=1 - int(it["y"])) for it in bank]


def main():
    RES.mkdir(parents=True, exist_ok=True)
    results = dict(
        Exp50_Human449_Astra=eval_finite_panel(load_exp50_items(), SEED),
        Exp79_VB256_M1equiv_Opus=eval_finite_panel(load_exp79_items(), SEED + 1000),
        HighICC_Clustered_100x6_Pop=eval_exact_population_dgp(SEED + 2000, n_cal_tasks=100, k_per_task=6, n_pop=20000),
    )
    (RES / "summary83.json").write_text(json.dumps(results, indent=2) + "\n")

    md = [
        "# Experiment 83 Results — Task-Clustered vs. Naive Artifact-Level Selective Risk Control (Lean 4.22.0 Lemmas + 1,000-Trial Validation)",
        "",
        "- **Date:** 12-25-2026 | **Spend:** `$0.00` (CPU Python + Lean 4.22.0; zero LLM calls).",
        "- **Lean 4.22.0 Formal Lemmas (`lean/ClusteredRiskControl.lean`):** `5/5` deterministic algebraic/combinatorial theorems kernel-verified with `0 sorry`, `0 Lean.ofReduceBool`, standard/empty axioms only (`channel1_zero_false_alarms`, `channel2_reffree_zero_false_alarms`, `dual_channel_zero_false_alarms` [0 axioms]; `cluster_sum_bounded`, `fixed_sequence_first_unsafe` [`{propext, Quot.sound}`]), paired analytically with the published Hoeffding–Bentkus UCB (Bates et al., 2021; Angelopoulos et al., 2025).",
        "- **Distinction (per Codex QA `AMENDMENT_01`):** `HighICC_Clustered_100x6_Pop` evaluates **exact population miscoverage** `Pr(R_pop(hat_lam) > alpha)` over `1,000` fresh i.i.d. `100`-task calibration draws against a `20,000`-task population; real finite panels (`Exp50_Human449_Astra`, `Exp79_VB256_M1equiv_Opus`) report **50/50 held-out split exceedance** `Pr(R_test(hat_lam) > alpha)` alongside selection rate and both unconditional (0 on non-selected splits) and conditional acceptance.",
        "",
        "| Benchmark | Metric | Tasks / Arts | `α` | Clustered Rate (`≤0.05`) | Clust. Select / Uncond. Acc (Cond.) | Naive Art. Rate | Naive Select / Uncond. Acc (Cond.) |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for name, r in results.items():
        mtype = "Pop. Miscov." if r["metric_type"] == "exact_population_miscoverage" else "Heldout Exc."
        ck = "clustered_miscoverage" if mtype == "Pop. Miscov." else "clustered_exceedance"
        nk = "naive_miscoverage" if mtype == "Pop. Miscov." else "naive_exceedance"
        for alpha, d in r["by_alpha"].items():
            md.append(
                f"| `{name}` | {mtype} | {r['n_tasks']} / {r['n_items']} | {alpha} | "
                f"**{d[ck]:.4f}** | {d['clustered_select_rate']:.3f} / {d['clustered_uncond_accept']:.3f} ({d['clustered_cond_accept']:.3f}) | "
                f"{d[nk]:.4f} | {d['naive_select_rate']:.3f} / {d['naive_uncond_accept']:.3f} ({d['naive_cond_accept']:.3f}) |"
            )
    (E83 / "results.md").write_text("\n".join(md) + "\n")

    # Regenerate clean publication figure
    fig, ax = plt.subplots(figsize=(7.8, 3.4))
    short = ["Exp 50 Human\n(50/50 split, α=0.15)", "Exp 50 Human\n(50/50 split, α=0.10)", "High-ICC 100×6\n(Exact Pop., α=0.10)", "High-ICC 100×6\n(Exact Pop., α=0.15)"]
    cl_vals = [
        100 * results["Exp50_Human449_Astra"]["by_alpha"]["0.15"]["clustered_exceedance"],
        100 * results["Exp50_Human449_Astra"]["by_alpha"]["0.10"]["clustered_exceedance"],
        100 * results["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.10"]["clustered_miscoverage"],
        100 * results["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.15"]["clustered_miscoverage"],
    ]
    na_vals = [
        100 * results["Exp50_Human449_Astra"]["by_alpha"]["0.15"]["naive_exceedance"],
        100 * results["Exp50_Human449_Astra"]["by_alpha"]["0.10"]["naive_exceedance"],
        100 * results["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.10"]["naive_miscoverage"],
        100 * results["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.15"]["naive_miscoverage"],
    ]
    x = np.arange(len(short)); w = 0.34
    ax.bar(x - w / 2, cl_vals, w, label="Task-Clustered LTT (Theorem 1, Ours)", color="#1b9e77")
    ax.bar(x + w / 2, na_vals, w, label="Naive Artifact-Level LTT (Unclustered)", color="#d95f02")
    ax.axhline(5.0, color="black", linestyle="--", linewidth=1.2, label="Nominal level δ = 5.0%")
    for i, v in enumerate(cl_vals):
        ax.text(i - w / 2, v + 0.5, f"{v:.1f}%", ha="center", va="bottom", fontsize=8, fontweight="bold", color="#1b9e77")
    for i, v in enumerate(na_vals):
        ax.text(i + w / 2, v + 0.5, f"{v:.1f}%", ha="center", va="bottom", fontsize=8, color="#d95f02")
    ax.set_xticks(x); ax.set_xticklabels(short, fontsize=8)
    ax.set_ylabel("Risk-Violation Rate (%) at δ=0.05")
    ax.set_ylim(0, max(max(na_vals) + 6, 26))
    ax.set_title("Task-Clustered vs. Unclustered Selective Risk Control (1,000 Trials)")
    ax.legend(fontsize=7.8, loc="upper right")
    ax.grid(axis="y", alpha=0.3)
    fig.tight_layout()
    FIG_OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_OUT, bbox_inches="tight")
    plt.close(fig)
    print("EXP83_AMENDED_OK")
    print((E83 / "results.md").read_text())


if __name__ == "__main__":
    main()
