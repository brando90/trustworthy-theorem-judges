"""Rebuild the training-source figure from the two registered contrasts."""
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "experiments/README.md").is_file())
DEST = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/training_cohorts.pdf"


def main():
    results = json.loads((HERE/"summary.json").read_text())
    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "axes.spines.top": False,
                         "axes.spines.right": False, "axes.spines.left": False,
                         "axes.edgecolor": "#91a2b0", "text.color": "#152b3c",
                         "axes.labelcolor": "#152b3c", "ytick.color": "#395061",
                         "xtick.color": "#395061"})
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.05, 2.65), gridspec_kw={"width_ratios":[1.23, 1]})
    fig.subplots_adjust(left=.091, bottom=.225, top=.83, right=.98, wspace=.28)
    left.set_title("A    Fitted loss minus judge average", loc="left", fontsize=10, weight="bold")
    left.axhline(0, color="#6b7982", linestyle="--", linewidth=1)
    for panel, marker, label, color in [("new","o","Newer target","#006d73"),
                                        ("old","s","Older target","#a34316")]:
        target = results["panels"][panel]
        points = [r["family_rps"] - target["average"]["family_rps"] for r in target["by_count"]]
        left.plot(range(8), points, marker=marker, color=color, ms=4, lw=1.55)
        left.text(3.1, .022 if panel=="new" else -.032, label, color=color, weight="bold")
    left.set(xticks=range(8), ylim=(-.041,.041), xlabel="Families drawn from newer cohort (of 7)")
    left.yaxis.set_major_formatter(FuncFormatter(lambda y, _: f"{y:+.2f}" if y else "0"))
    right.set_title("B    Paired loss differences", loc="left", fontsize=10, weight="bold")
    right.axvline(0, color="#6b7982", linestyle="--", linewidth=1, zorder=0)
    for y, name, label in [(1,"transfer_minus_same","Opposite − same cohort"),
                            (0,"balanced_minus_average","Mixed − judge average")]:
        record = results["contrasts"][name]
        point = record["mean"]
        lo, hi = record["interval975"]
        right.errorbar(point, y, xerr=[[point-lo],[hi-point]], color="#294e73", fmt="o",
                       linewidth=1.8, capsize=3)
        right.text(-.023, y+.26, label, bbox=dict(facecolor="white", edgecolor="none",pad=.35))
        right.text(point, y-.27, f"{point:+.4f}", ha="center", va="center", color="#294e73",
                   bbox=dict(facecolor="white",edgecolor="none",pad=.35))
    right.set(yticks=[], xticks=[-.02,0,.02,.04,.06], xlim=(-.025,.062), ylim=(-.55,1.55),
              xlabel="RPS difference (97.5% intervals)")
    for ax in (left,right):
        ax.tick_params(axis="both",length=0,pad=4)
    fig.savefig(DEST, metadata={"CreationDate":None,"ModDate":None})
    plt.close(fig)


if __name__ == "__main__":
    main()
