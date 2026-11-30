#!/usr/bin/env python3
"""Generate crisp 300-DPI crimson/charcoal/slate figures from verified experiment receipts."""

import collections
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[3]
ASSETS_DIR = Path(__file__).resolve().parents[1] / "assets"

CRIMSON = "#8C1515"
CHARCOAL = "#2E2D29"
SLATE = "#64748B"
LIGHT_SLATE = "#CBD5E1"
MUTED = "#5F6368"
GRID = "#E5E7EB"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.edgecolor": "#CCCCCC",
    "axes.linewidth": 0.8,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
})


def make_exp22_mse_decomp() -> Path:
    fig, ax = plt.subplots(figsize=(5.35, 3.15), dpi=300)
    labels = [
        "Train\n(30 art / 10 tasks)",
        "Validation\n(15 art / 5 tasks)",
        "Test, all\n(30 art / 10 tasks)",
        "Test, ordinary\n(24 art / 8 tasks)",
    ]
    bias = np.array([8.0, 28.0, 55.0, 58.0])
    scale = np.array([0.5, 2.0, 2.0, 16.0])
    assoc = np.array([91.0, 70.0, 43.0, 26.0])
    totals = bias + scale + assoc
    bias_n = 100.0 * bias / totals
    scale_n = 100.0 * scale / totals
    assoc_n = 100.0 * assoc / totals

    y = np.arange(len(labels))
    h = 0.54

    ax.barh(y, bias_n, height=h, color=CRIMSON, label="Bias² (unseen)")
    ax.barh(y, scale_n, left=bias_n, height=h, color=SLATE, label="Scale (unseen)")
    ax.barh(
        y, assoc_n, left=bias_n + scale_n, height=h,
        color=LIGHT_SLATE, edgecolor="#94A3B8", linewidth=0.5,
        label="2sₓsᵧ(1−r) (seen)"
    )

    for i in range(len(labels)):
        ax.text(bias_n[i] / 2, y[i], f"{bias[i]:.0f}%", va="center", ha="center",
                color="white", fontsize=8.8 if bias[i] < 12 else 9.5, fontweight="bold")
        if scale[i] >= 10:
            ax.text(bias_n[i] + scale_n[i] / 2, y[i], f"{scale[i]:.0f}%", va="center", ha="center",
                    color="white", fontsize=9.0, fontweight="bold")
        ax.text(bias_n[i] + scale_n[i] + assoc_n[i] / 2, y[i], f"{assoc[i]:.0f}%", va="center",
                ha="center", color=CHARCOAL, fontsize=9.5, fontweight="bold")

    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=8.4, color=CHARCOAL)
    ax.set_xlim(0, 100)
    ax.set_xlabel("Share of mean squared error on [0, 1] scale (%)", fontsize=8.6, color=CHARCOAL)
    ax.set_title("Exp. 22: Correlation sees only 26%–43% of Test MSE",
                 fontsize=9.6, fontweight="bold", color=CHARCOAL, pad=26, loc="left")
    ax.legend(loc="upper center", bbox_to_anchor=(0.48, 1.15), ncol=3, frameon=False,
              fontsize=7.6, columnspacing=1.0, handletextpad=0.4)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(axis="x", linestyle="--", linewidth=0.5, color=GRID, alpha=0.8)
    ax.set_axisbelow(True)
    ax.tick_params(axis="x", labelsize=8.3, colors=MUTED)
    fig.text(0.03, 0.015, "Selected H2 judge overscores Test by +0.18 on [0,1] (0.653 vs. 0.472).",
             fontsize=7.4, color=MUTED)
    plt.tight_layout(rect=[0, 0.05, 1, 0.96])
    out = ASSETS_DIR / "fig_exp22_mse_decomp.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    return out


def make_exp25_scatter() -> Path:
    data_dirs = sorted((REPO_ROOT / "experiments").glob("27_*/data_11-24-2026"))
    if not data_dirs:
        raise FileNotFoundError("Could not locate experiments/27_*/data_11-24-2026")
    d = data_dirs[0]

    hum: dict[str, tuple[str, float]] = {}
    for split in ("old", "new"):
        with (d / f"human_ratings_{split}_11-24-2026.csv").open() as fh:
            for r in csv.DictReader(fh):
                vals = [int(v) for v in r["ratings_sorted_0to5_rater_identity_removed"].split()]
                hum[r["item"]] = (split, float(np.mean(vals)))

    js: dict[tuple[str, str], list[int]] = collections.defaultdict(list)
    with (d / "judge_scores_h2_11-24-2026.csv").open() as fh:
        for r in csv.DictReader(fh):
            js[(r["judge"], r["item"])].append(int(r["score_0to5"]))

    fig, axs = plt.subplots(1, 2, figsize=(5.8, 2.75), dpi=300, sharex=True, sharey=True)
    want = [("H2_astra", "GPT-6 Astra (3 H2 calls)"), ("H2_opus", "Claude Opus 5.5 (3 H2 calls)")]
    col = {"old": CRIMSON, "new": SLATE}
    markers = {"old": "o", "new": "s"}

    for ax, (jn, title) in zip(axs, want):
        for split in ("old", "new"):
            items = [i for i, (s, _) in hum.items() if s == split and (jn, i) in js]
            x = np.array([hum[i][1] for i in items])
            y = np.array([np.mean(js[(jn, i)]) for i in items])
            rng = np.random.default_rng(0)
            jitter_x = x + rng.uniform(-0.04, 0.04, len(x))
            offset = float(np.mean(y - x))
            ax.scatter(
                jitter_x, y, s=20, alpha=0.78, color=col[split], marker=markers[split],
                edgecolors="white", linewidths=0.35,
                label=f"{split}: mean {offset:+.2f}",
            )
        ax.plot([0, 5], [0, 5], color="#111111", lw=1.1, ls="--", zorder=3)
        ax.set_title(title, fontsize=9.5, fontweight="bold", color=CHARCOAL, pad=5)
        ax.set_xlabel("Mean human rating (0–5)", fontsize=8.8, color=CHARCOAL)
        ax.set_xlim(-0.15, 5.15)
        ax.set_ylim(-0.15, 5.20)
        ax.set_xticks([0, 1, 2, 3, 4, 5])
        ax.set_yticks([0, 1, 2, 3, 4, 5])
        ax.tick_params(labelsize=8.4, colors=MUTED)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.grid(True, linestyle="--", linewidth=0.5, color=GRID)
        ax.set_axisbelow(True)
        ax.legend(loc="lower right", frameon=True, facecolor="white", edgecolor=GRID,
                  framealpha=0.95, fontsize=8.2)

    axs[0].set_ylabel("Mean judge score (0–5)", fontsize=8.8, color=CHARCOAL)
    plt.tight_layout(pad=0.65)
    out = ASSETS_DIR / "fig_exp25_scatter.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)
    return out


def make_exp27_heldout() -> Path:
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(5.35, 3.25), dpi=300,
        gridspec_kw={"height_ratios": [1.3, 1.0]}
    )

    names_top = ["Constant per set", "Raw H2 judge", "CE-fit F8 judge"]
    pts_top = [0.110, 0.100, 0.075]
    lo_top = [0.074, 0.056, 0.047]
    hi_top = [0.151, 0.154, 0.109]
    cols_top = [SLATE, CHARCOAL, CRIMSON]
    y1 = np.arange(len(names_top))

    ax1.barh(y1, pts_top, height=0.50, color=cols_top, alpha=0.88)
    xerr1 = np.array([np.array(pts_top) - np.array(lo_top), np.array(hi_top) - np.array(pts_top)])
    ax1.errorbar(pts_top, y1, xerr=xerr1, fmt="o", color="#111111", ecolor="#111111",
                 elinewidth=1.4, capsize=3.5, markersize=4)
    for i, (pt, l, h) in enumerate(zip(pts_top, lo_top, hi_top)):
        ax1.text(h + 0.005, y1[i], f"{pt:.3f} [{l:.3f}, {h:.3f}]", va="center", ha="left",
                 fontsize=8.0, color=CRIMSON if i == 2 else CHARCOAL,
                 fontweight="bold" if i == 2 else "normal")
    ax1.set_yticks(y1)
    ax1.set_yticklabels(names_top, fontsize=8.4, color=CHARCOAL)
    ax1.set_xlim(0, 0.255)
    ax1.set_xlabel("Held-out RPS (lower is better; 95% CI)", fontsize=8.3, color=CHARCOAL)
    ax1.set_title("Exp. 27 Held-Out Test (20 tasks, 70 artifacts)",
                  fontsize=9.5, fontweight="bold", color=CHARCOAL, loc="left", pad=6)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.grid(axis="x", linestyle="--", linewidth=0.5, color=GRID)
    ax1.set_axisbelow(True)
    ax1.tick_params(axis="x", labelsize=8.0, colors=MUTED)

    names_bot = ["vs. Raw H2", "vs. Const./set"]
    pts_bot = [-0.025, -0.035]
    lo_bot = [-0.049, -0.076]
    hi_bot = [-0.005, +0.002]
    y2 = np.arange(len(names_bot))
    xerr2 = np.array([np.array(pts_bot) - np.array(lo_bot), np.array(hi_bot) - np.array(pts_bot)])

    ax2.axvline(0.0, color="#111111", linestyle="--", linewidth=1.0)
    ax2.errorbar(pts_bot, y2, xerr=xerr2, fmt="o", color=CRIMSON, ecolor=CRIMSON,
                 elinewidth=2.0, capsize=4, markersize=6)
    labels_bot = [
        f"{pts_bot[0]:+.3f} [{lo_bot[0]:+.3f}, {hi_bot[0]:+.3f}] (strictly < 0)".replace("-", "−"),
        f"{pts_bot[1]:+.3f} [{lo_bot[1]:+.3f}, {hi_bot[1]:+.3f}] (0.002 > 0)".replace("-", "−"),
    ]
    for i, txt in enumerate(labels_bot):
        ax2.text(0.009, y2[i], txt, va="center", ha="left",
                 fontsize=7.9, color=CRIMSON if i == 1 else CHARCOAL, fontweight="bold")
    ax2.set_yticks(y2)
    ax2.set_yticklabels(names_bot, fontsize=8.4, color=CHARCOAL)
    ax2.set_xlim(-0.088, 0.162)
    ax2.set_ylim(-0.6, 1.6)
    ax2.set_xlabel("Paired ΔRPS = CE-fit F8 − Baseline (< 0 = better)", fontsize=8.3, color=CHARCOAL)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(axis="x", linestyle="--", linewidth=0.5, color=GRID)
    ax2.set_axisbelow(True)
    ax2.tick_params(axis="x", labelsize=8.0, colors=MUTED)

    plt.tight_layout(pad=0.8)
    out = ASSETS_DIR / "fig_exp27_heldout.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    return out


def make_exp29_30_nested_power() -> Path:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(5.75, 3.05), dpi=300)

    cohorts = ["Pooled\n(50 tasks)", "Old\n(25 tasks)", "New\n(25 tasks)"]
    const_pts = [0.1186, 0.1825, 0.0708]
    const_lo = [0.0924, 0.1513, 0.0440]
    const_hi = [0.1458, 0.2169, 0.1001]
    cand_pts = [0.0684, 0.1031, 0.0424]
    cand_lo = [0.0528, 0.0797, 0.0279]
    cand_hi = [0.0866, 0.1340, 0.0581]

    x = np.arange(len(cohorts)) * 1.38
    w = 0.34
    c_err = [np.array(const_pts) - np.array(const_lo), np.array(const_hi) - np.array(const_pts)]
    j_err = [np.array(cand_pts) - np.array(cand_lo), np.array(cand_hi) - np.array(cand_pts)]

    ax1.bar(x - 0.19, const_pts, width=w, color=SLATE, yerr=c_err, capsize=3,
            error_kw={"elinewidth": 1.0, "ecolor": CHARCOAL}, label="Set-aware const.")
    ax1.bar(x + 0.19, cand_pts, width=w, color=CRIMSON, yerr=j_err, capsize=3,
            error_kw={"elinewidth": 1.0, "ecolor": "#111111"}, label="candidate-fsc-v1")

    for i in range(len(cohorts)):
        ax1.text(x[i] - 0.19, const_hi[i] + 0.006, f"{const_pts[i]:.4f}", ha="center", va="bottom",
                 fontsize=6.6, color=SLATE, fontweight="bold")
        ax1.text(x[i] + 0.06, cand_hi[i] + 0.006, f"{cand_pts[i]:.4f}", ha="left", va="bottom",
                 fontsize=6.6, color=CRIMSON, fontweight="bold")

    ax1.set_xticks(x)
    ax1.set_xticklabels(cohorts, fontsize=7.9, color=CHARCOAL)
    ax1.set_xlim(-0.58, x[-1] + 0.72)
    ax1.set_ylim(0, 0.295)
    ax1.set_ylabel("RPS (lower is better; 95% CI)", fontsize=8.1, color=CHARCOAL)
    ax1.set_title("Exp. 29: 50-task OOF\n(opened panel, 445 ratings)", fontsize=8.6, fontweight="bold", color=CHARCOAL)
    ax1.legend(loc="upper right", frameon=False, fontsize=7.1)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.grid(axis="y", linestyle="--", linewidth=0.5, color=GRID)
    ax1.set_axisbelow(True)
    ax1.tick_params(axis="y", labelsize=7.8, colors=MUTED)

    m_meas = np.array([6, 10, 16, 20])
    ub_meas = np.array([0.030, 0.018, 0.007, 0.0020])
    m_ext = np.linspace(20, 26, 50)
    ub_ext = -0.035133 + 0.037142 * np.sqrt(20.0 / m_ext)

    ax2.axhline(0.0, color="#111111", linestyle="--", linewidth=1.0)
    ax2.plot(m_meas, ub_meas, "o-", color=CHARCOAL, linewidth=1.8, markersize=5, label="Measured")
    ax2.plot(m_ext, ub_ext, "--", color=CRIMSON, linewidth=1.8, label="1/√m curve")
    ax2.plot([23], [-0.0005], "o", color=CRIMSON, markersize=6)
    ax2.annotate("m=20: +0.0020\n(+2,240 ratings: +0.002)",
                 xy=(20, 0.002), xytext=(11.2, 0.0185),
                 arrowprops=dict(arrowstyle="->", color=CHARCOAL, lw=0.8),
                 fontsize=6.7, color=CHARCOAL, fontweight="bold")
    ax2.annotate("Crosses 0 at m=23\n(−0.0005)",
                 xy=(23, -0.0005), xytext=(14.5, -0.0115),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9),
                 fontsize=7.0, color=CRIMSON, fontweight="bold")

    ax2.set_xlim(5, 26.5)
    ax2.set_ylim(-0.014, 0.035)
    ax2.set_xlabel("Held-out tasks m", fontsize=8.1, color=CHARCOAL)
    ax2.set_ylabel("Upper 95% CI of ΔRPS", fontsize=8.1, color=CHARCOAL)
    ax2.set_title("Exp. 30: Power bottleneck\n(F8 refit; m=23 crossing)", fontsize=8.6, fontweight="bold", color=CHARCOAL)
    ax2.legend(loc="upper right", frameon=False, fontsize=7.0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(True, linestyle="--", linewidth=0.5, color=GRID)
    ax2.set_axisbelow(True)
    ax2.tick_params(labelsize=7.8, colors=MUTED)

    plt.tight_layout(pad=0.8)
    out = ASSETS_DIR / "fig_exp29_30_nested_power.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    return out


def make_exp32_compression() -> Path:
    fig, ax = plt.subplots(figsize=(5.25, 3.05), dpi=300)
    bins = ["[0, 1)\nn=11", "[1, 2)\nn=14", "[2, 3)\nn=19", "[3, 4)\nn=14", "[4, 5]\nn=17"]
    resids = [0.748, 0.710, 0.394, -0.157, -0.557]
    colors = [CRIMSON if r > 0 else CHARCOAL for r in resids]
    x = np.arange(len(bins))

    ax.axhline(0.0, color="#111111", linewidth=1.0)
    ax.axhline(0.186, color=CRIMSON, linestyle="--", linewidth=1.2,
               label="Cohort mean +0.186 [−0.096, +0.442], p(bias ≤ 0) = 0.088")
    ax.bar(x, resids, width=0.56, color=colors, alpha=0.90)

    for i, r in enumerate(resids):
        offset = 0.035 if r >= 0 else -0.045
        va = "bottom" if r >= 0 else "top"
        ax.text(x[i], r + offset, f"{r:+.3f}".replace("-", "−"), ha="center", va=va, fontsize=8.6,
                fontweight="bold", color=CRIMSON if r > 0 else CHARCOAL)

    ax.text(2.90, 0.60, "r = −0.596\n(center compression)", fontsize=8.2,
            fontweight="bold", color=CRIMSON,
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#FDEAEA", edgecolor=CRIMSON, lw=0.8))

    ax.set_xticks(x)
    ax.set_xticklabels(bins, fontsize=8.4, color=CHARCOAL)
    ax.set_ylim(-0.82, 0.98)
    ax.set_xlabel("Artifact human-mean rating bin (75 old artifacts, 25 tasks)", fontsize=8.4, color=CHARCOAL)
    ax.set_ylabel("Mean residual (Judge − Human)", fontsize=8.4, color=CHARCOAL)
    ax.set_title("Exp. 32: Overscores weak & underscores strong old items",
                 fontsize=9.3, fontweight="bold", color=CHARCOAL, loc="left", pad=8)
    ax.legend(loc="lower left", frameon=False, fontsize=7.2)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(axis="y", linestyle="--", linewidth=0.5, color=GRID)
    ax.set_axisbelow(True)
    ax.tick_params(axis="y", labelsize=8.0, colors=MUTED)

    plt.tight_layout(pad=0.8)
    out = ASSETS_DIR / "fig_exp32_compression.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    return out


def generate_all() -> list[Path]:
    ASSETS_DIR.mkdir(parents=True, exist_ok=True)
    return [
        make_exp22_mse_decomp(),
        make_exp25_scatter(),
        make_exp27_heldout(),
        make_exp29_30_nested_power(),
        make_exp32_compression(),
    ]


if __name__ == "__main__":
    for p in generate_all():
        print(f"Generated {p} ({p.stat().st_size} bytes)")
