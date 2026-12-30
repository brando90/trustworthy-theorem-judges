"""Deterministic vector figure for the paper. Uses only the frozen bounds receipt."""

import json
from pathlib import Path
import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
PAPER = (
    next(p for p in HERE.parents if (p / "paper_latex").is_dir())
    / "paper_latex/ICML_2027_Trustworthy_Judges"
)
mpl.rcParams.update(
    {
        "font.size": 8.1,
        "pdf.fonttype": 42,
        "axes.labelcolor": "#213145",
        "text.color": "#213145",
        "xtick.color": "#3C4C60",
        "ytick.color": "#3C4C60",
    }
)
d = json.loads((HERE / "bounds.json").read_text())
curve = d["modes"]["primary"]["curve"][:9]
points = sorted(x["gap"] for x in d["single"])
fig, (a, b) = plt.subplots(1, 2, figsize=(6.72, 2.06))
fig.subplots_adjust(left=0.093, right=0.98, bottom=0.215, top=0.83, wspace=0.31)
ink, blue, rust = "#20324a", "#026E79", "#B64117"
for ax in (a, b):
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#dfE5e8", lw=0.55)
    ax.axhline(0, color=ink, lw=0.8)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=3)
a.set_title(
    "(a)  Range of AUROC differences", loc="left", fontsize=9.2, fontweight="bold"
)
b.set_title(
    "(b)  All 89 single-miss scenarios", loc="left", fontsize=9.2, fontweight="bold"
)
a.set_ylabel("Judges minus humans", labelpad=1)
x = list(range(len(curve)))
lo = [r["gap_lo"] for r in curve]
hi = [r["gap_hi"] for r in curve]
a.vlines(x, lo, hi, lw=2.2, color="#87b9c0")
a.scatter(x, hi, s=14, c=blue, zorder=3)
a.scatter(x, lo, s=14, c=[blue] + [rust] * 8, zorder=3)
a.set(
    xticks=x,
    yticks=[-0.2, -0.1, 0, 0.1, 0.2, 0.3],
    xlim=(-0.32, 8.35),
    ylim=(-0.21, 0.337),
)
a.set_xlabel("Additional missed defects", labelpad=2)
a.text(-0.23, 0.195, "Upper", color=blue, fontsize=8)
a.text(-0.23, -0.139, "Lower", color=rust, fontsize=8)
b.axhline(curve[0]["gap_lo"], color=ink, lw=0.75, ls=(0, (3, 3)))
b.scatter(range(1, 90), points, c=[rust, ink] + [blue] * 87, s=8, linewidth=0, zorder=3)
b.set(
    xticks=[1, 20, 40, 60, 80],
    yticks=[0, 0.04, 0.08, 0.12],
    xlim=(-2, 92),
    ylim=(-0.033, 0.138),
)
b.text(0, 0.071, "No misses (+0.065)", fontsize=7.6, color=ink)
b.text(37, 0.112, "87 retain the lead", fontsize=7.5, color=blue)
b.annotate(
    "1 reversal",
    xy=(1, points[0]),
    xytext=(13, -0.026),
    color=rust,
    fontsize=7.8,
    arrowprops=dict(arrowstyle="-", color=rust, lw=0.75),
)
b.annotate(
    "1 tie",
    xy=(2, 0),
    xytext=(35, 0.009),
    color=ink,
    fontsize=7.8,
    arrowprops=dict(arrowstyle="-", color=ink, lw=0.75),
)
b.set_xlabel("File ordered by paired difference", labelpad=2)
fig.savefig(
    PAPER / "figures/fig_missed_defects.pdf",
    metadata={"CreationDate": None, "Creator": None},
)
