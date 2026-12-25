#!/usr/bin/env python3
"""Generate Figure 2 (fig_main_murphy_and_risk_control.pdf):
Left panel: Family B (6-feature ordinal judge on 449 real human ratings) Murphy MCB & DSC decomposition.
Right panel: Finite-Sample Task-Clustered vs. Naive Artifact-Level Selective Risk Control (1,000 trials, delta=0.05).
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
S78 = json.loads((ROOT / "experiments/78_matched_method2_pearson_vs_method4_rps_ce_brier_with_recal_on_449_human_ratings_start_25Dec2026/results/summary78.json").read_text())
S83 = json.loads((ROOT / "experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/results/summary83.json").read_text())
OUT = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_main_murphy_and_risk_control.pdf"


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.25))
    fig.subplots_adjust(wspace=0.28)

    # Left: Family B nested LOTO Murphy MCB vs DSC
    fam_b = S78["nested_loto"]["family_B_features"]
    keys = ["M2_pearson_raw", "M2_pearson_recal", "M4_rps", "M4_ce", "M4_brier"]
    labs = ["Raw\nPearson", "Ord.-Fitted\nPearson", "RPS\n(Ours)", "CE", "Brier"]
    mcb = [fam_b[k]["mcb"] for k in keys]
    dsc = [fam_b[k]["dsc"] for k in keys]
    x = np.arange(len(keys))
    w = 0.36
    ax1.bar(x - w / 2, mcb, w, label="Miscalibration (MCB ↓)", color="#d95f02")
    ax1.bar(x + w / 2, dsc, w, label="Discrimination (DSC ↑)", color="#2b6cb0")
    for i, v in enumerate(mcb):
        ax1.text(i - w / 2, v + 0.0025, f"{v:.3f}", ha="center", va="bottom", fontsize=7.2, color="#a63603")
    for i, v in enumerate(dsc):
        ax1.text(i + w / 2, v + 0.0025, f"{v:.3f}", ha="center", va="bottom", fontsize=7.2, color="#1a365d")
    ax1.set_xticks(x); ax1.set_xticklabels(labs, fontsize=7.8)
    ax1.set_ylabel("Murphy Component (RPS scale)")
    ax1.set_ylim(0, 0.125)
    ax1.set_title("(a) Objective Murphy Decomposition (449 Ratings)", fontsize=9.2)
    ax1.legend(fontsize=7.3, loc="upper right")
    ax1.grid(axis="y", alpha=0.3)

    # Right: Clustered vs Naive LTT
    short = ["Human Panel\n(split, α=0.10)", "Human Panel\n(split, α=0.15)", "Synth. High-ICC\n(pop., α=0.10)", "Synth. High-ICC\n(pop., α=0.15)"]
    cl_vals = [
        100 * S83["Exp50_Human449_Astra"]["by_alpha"]["0.10"]["clustered_exceedance"],
        100 * S83["Exp50_Human449_Astra"]["by_alpha"]["0.15"]["clustered_exceedance"],
        100 * S83["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.10"]["clustered_miscoverage"],
        100 * S83["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.15"]["clustered_miscoverage"],
    ]
    na_vals = [
        100 * S83["Exp50_Human449_Astra"]["by_alpha"]["0.10"]["naive_exceedance"],
        100 * S83["Exp50_Human449_Astra"]["by_alpha"]["0.15"]["naive_exceedance"],
        100 * S83["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.10"]["naive_miscoverage"],
        100 * S83["HighICC_Clustered_100x6_Pop"]["by_alpha"]["0.15"]["naive_miscoverage"],
    ]
    x2 = np.arange(len(short))
    ax2.bar(x2 - w / 2, cl_vals, w, label="Task-Clustered LTT (Theorem 1)", color="#1b9e77")
    ax2.bar(x2 + w / 2, na_vals, w, label="Naive Artifact-Level LTT", color="#d95f02")
    ax2.axhline(5.0, color="black", linestyle="--", linewidth=1.1, label="Nominal δ = 5.0%")
    for i, v in enumerate(cl_vals):
        ax2.text(i - w / 2, v + 0.5, f"{v:.1f}%", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color="#1b9e77")
    for i, v in enumerate(na_vals):
        ax2.text(i + w / 2, v + 0.5, f"{v:.1f}%", ha="center", va="bottom", fontsize=7.4, color="#a63603")
    ax2.set_xticks(x2); ax2.set_xticklabels(short, fontsize=7.5)
    ax2.set_ylabel("Risk-Violation Rate (%) at δ=0.05")
    ax2.set_ylim(0, 26.5)
    ax2.set_title("(b) Task-Clustered vs. Naive Risk Control", fontsize=9.2)
    ax2.legend(fontsize=7.2, loc="upper right")
    ax2.grid(axis="y", alpha=0.3)

    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT, bbox_inches="tight")
    plt.close(fig)
    print("FIG_MAIN_MURPHY_RISK_OK:", OUT)


if __name__ == "__main__":
    main()
