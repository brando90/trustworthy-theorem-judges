#!/usr/bin/env python3
"""Generate Figure 3 (fig_main_reffree_and_wild_witnesses.pdf):
Left panel: Reference-Free Dual-Channel Lean 4.22.0 Witness Verification (40-task aligned bank: matched text-only FA 0%, witness Cert FA 0%, Cert Recall 100%, contrasted with unaligned 24-task text-only FA).
Right panel: Real Wild Agent-Generated Lean Artifacts (N=32 stratified slice: Mean Human FSC Rating for Flagged vs. Unflagged artifacts).
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
S79 = json.loads((ROOT / "experiments/79_vb256_cue_free_wrong_program_certified_completeness_start_25Dec2026/results/summary79.json").read_text())
S81 = json.loads((ROOT / "experiments/81_ref_free_executable_oracle_and_dual_witness_40_multidomain_vb256_start_25Dec2026/results/summary81.json").read_text())
S82 = json.loads((ROOT / "experiments/82_wild_agent_artifacts_witness_audit_and_human_rating_bridge_start_25Dec2026/results/summary82.json").read_text())
OUT = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_main_reffree_and_wild_witnesses.pdf"
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.25))
    fig.subplots_adjust(wspace=0.28)
    labels = ["Claude Opus 5.5", "GPT-6 Astra", "Gemini 4 Neon"]
    x = np.arange(len(MODELS))
    w = 0.20

    # Left: Unaligned 24-task FA vs Aligned 40-task matched text FA, Witness Cert FA, Witness Cert Recall
    e79_fa = [100.0 * int(S79["by_model"][m]["modes"]["M1_equiv"]["rw_fa"].split("/")[0]) / 24.0 for m in MODELS]
    e81_m1_fa = [100.0 * S81["by_model"][m]["m1_equiv"]["rw_fa_n"] / 40.0 for m in MODELS]
    e81_fa = [100.0 * S81["by_model"][m]["reffree_dual_witness"]["cert_fa_n"] / 40.0 for m in MODELS]
    e81_rec = [S81["by_model"][m]["reffree_dual_witness"]["cert_total_pct"] for m in MODELS]

    ax1.bar(x - 1.5 * w, e79_fa, w, label="Unaligned 24-Task Ref-Free FA", color="#d95f02")
    ax1.bar(x - 0.5 * w, e81_m1_fa, w, label="Aligned 40-Task Text-Only FA", color="#e6ab02")
    ax1.bar(x + 0.5 * w, e81_fa, w, label="Aligned 40-Task Witness Cert. FA", color="#1b9e77")
    ax1.bar(x + 1.5 * w, e81_rec, w, label="Aligned 40-Task Witness Recall", color="#2b6cb0")
    for i in range(3):
        ax1.text(i - 1.5 * w, e79_fa[i] + 2, f"{e79_fa[i]:.0f}%", ha="center", va="bottom", fontsize=6.8, color="#a63603")
        ax1.text(i - 0.5 * w, e81_m1_fa[i] + 2, "0%", ha="center", va="bottom", fontsize=6.8, color="#8c6700")
        ax1.text(i + 0.5 * w, e81_fa[i] + 2, "0%", ha="center", va="bottom", fontsize=6.9, fontweight="bold", color="#1b9e77")
        ax1.text(i + 1.5 * w, e81_rec[i] + 2, f"{e81_rec[i]:.0f}%", ha="center", va="bottom", fontsize=6.8, fontweight="bold", color="#1a365d")
    ax1.set_xticks(x); ax1.set_xticklabels(labels, fontsize=7.9)
    ax1.set_ylabel("Rate (%)")
    ax1.set_ylim(0, 130)
    ax1.set_title("(a) Reference-Free Witness Verification", fontsize=9.2)
    ax1.legend(fontsize=6.5, loc="upper right")
    ax1.grid(axis="y", alpha=0.3)

    # Right: Wild Agent Artifacts — Mean Human FSC Rating (Flagged vs Unflagged)
    w2 = 0.34
    mh_f = [S82["by_model"][m]["mean_human_certified"] for m in MODELS]
    mh_u = [S82["by_model"][m]["mean_human_uncertified"] for m in MODELS]
    ps = [S82["by_model"][m]["holm_human_p"] for m in MODELS]
    ax2.bar(x - w2 / 2, mh_f, w2, label="Flagged (Struct.+Lit.)", color="#7570b3")
    ax2.bar(x + w2 / 2, mh_u, w2, label="Unflagged", color="#66a61e")
    for i in range(3):
        ax2.text(i - w2 / 2, mh_f[i] + 0.08, f"{mh_f[i]:.2f}", ha="center", va="bottom", fontsize=7.3, color="#4a3d8a")
        ax2.text(i + w2 / 2, mh_u[i] + 0.08, f"{mh_u[i]:.2f}", ha="center", va="bottom", fontsize=7.3, color="#3b6b0e")
        star = "*" if ps[i] < 0.05 else ""
        ax2.text(i, 5.18, f"Δ={mh_f[i]-mh_u[i]:+.2f}{star}", ha="center", va="bottom", fontsize=7.3, fontweight="bold" if star else "normal")
    ax2.set_xticks(x); ax2.set_xticklabels(labels, fontsize=7.9)
    ax2.set_ylabel("Mean Human FSC Rating (0–5)")
    ax2.set_ylim(0, 5.75)
    ax2.set_title("(b) Wild Slice: Struct.+Lit. Flags vs. Human (N=32)", fontsize=9.2)
    ax2.legend(fontsize=7.1, loc="lower right")
    ax2.grid(axis="y", alpha=0.3)

    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT, bbox_inches="tight")
    plt.close(fig)
    print("FIG_MAIN_REFFREE_WILD_OK:", OUT)


if __name__ == "__main__":
    main()
