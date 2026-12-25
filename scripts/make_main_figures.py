#!/usr/bin/env python3
"""Generate Figure 1 (fig_main_framework_overview.pdf): Two-Stage Neuro-Symbolic Specification-Trust Framework."""
from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_main_framework_overview.pdf"


def box(ax, x, y, w, h, title, body, fc, ec, title_color="#111111"):
    p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.02,rounding_size=0.03", facecolor=fc, edgecolor=ec, linewidth=1.35)
    ax.add_patch(p)
    ax.text(x + w / 2, y + h - 0.12, title, ha="center", va="top", fontsize=8.3, fontweight="bold", color=title_color)
    ax.text(x + w / 2, y + h - 0.34, body, ha="center", va="top", fontsize=7.0, color="#222222", linespacing=1.28)


def arrow(ax, x0, y0, x1, y1, label=""):
    ax.annotate("", xy=(x1, y1), xytext=(x0, y0), arrowprops=dict(arrowstyle="-|>", color="#333333", lw=1.3, mutation_scale=11))
    if label:
        ax.text((x0 + x1) / 2, (y0 + y1) / 2 + 0.09, label, ha="center", va="bottom", fontsize=6.6, color="#444444", style="italic")


def main():
    fig, ax = plt.subplots(figsize=(9.6, 2.65))
    ax.set_xlim(0, 10.6)
    ax.set_ylim(0, 2.70)
    ax.axis("off")

    box(
        ax, 0.10, 0.42, 1.85, 1.86,
        "Input Artifact",
        "Executable Python\nreference oracle +\nCandidate Lean 4\nSpecification (Post)\n[Optional Gold Spec]",
        fc="#f4f6f8", ec="#5c6b73",
    )
    arrow(ax, 1.98, 1.35, 2.38, 1.35)

    box(
        ax, 2.40, 0.42, 2.85, 1.86,
        "Stage 1: Proper-Score Triage",
        "• Strictly proper RPS / CE scoring\n"
        "• PAV Murphy MCB / DSC diagnosis\n"
        "• Epistemic abstention (opaque code)\n"
        "• Task-Clustered LTT Risk Control\n"
        "  (Theorem 1: finite-sample risk ≤ α)",
        fc="#edf6f9", ec="#2b6cb0", title_color="#1a365d",
    )
    arrow(ax, 5.28, 1.35, 6.08, 1.35, "Uncertain /\nFlagged")

    box(
        ax, 6.10, 0.42, 4.38, 1.86,
        "Stage 2: Ref-Free Dual-Channel Witness Check",
        "Zero human gold Lean spec required (Proposition 1):\n"
        "• Ch. 1 (Unsound): ∃ x, Pre x ∧ ¬Post fn x\n"
        "  → Lean 4.22 kernel + Python oracle check\n"
        "• Ch. 2 (Incomplete): ∃ f_bug, (∀x, Pre x → Post f_bug x)\n"
        "  ∧ (∃x, Pre x ∧ f_bug x ≠ fn x) ⇒ 0% Certified FA",
        fc="#edf7ed", ec="#2f855a", title_color="#1c4532",
    )

    ax.text(5.3, 2.52, "Two-Stage Neuro-Symbolic Specification-Trust Framework", ha="center", va="center", fontsize=10.0, fontweight="bold", color="#111111")
    ax.text(5.3, 0.15, "Correlations miss offset, scale, and base rates; unaligned text-only judges over-flag valid rewrites. Combining Stages 1 & 2 yields task-clustered risk control and zero-FA kernel certificates.", ha="center", va="center", fontsize=7.0, color="#444444", style="italic")

    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT, bbox_inches="tight")
    plt.close(fig)
    print("FIG_MAIN_OVERVIEW_OK:", OUT)


if __name__ == "__main__":
    main()
