"""Compare paired human rating forecasts and show actual filter transitions."""

from pathlib import Path
import json

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
OUT = (
    ROOT
    / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_main_reffree_and_wild_witnesses.pdf"
)


def main():
    (source,) = (ROOT / "experiments").glob(
        "**/87_compare_specification_judges_*/summary.json"
    )
    data = json.loads(source.read_text())["natural"]
    fig, (left, right) = plt.subplots(
        1, 2, figsize=(9.5, 2.55), gridspec_kw={"width_ratios": [1.3, 1]}
    )
    fig.subplots_adjust(wspace=0.48, bottom=0.24, top=0.77, left=0.15, right=0.99)
    left.set_title(
        "A   Complete files with gold minus signatures",
        loc="left",
        weight="bold",
        fontsize=9.5,
        pad=15,
    )
    left.axvline(0, ls="--", color="#637484", lw=1)
    labels = []
    for y, (key, name) in enumerate(
        [("without_extremes", "Excluding sorting"), ("all", "Selected files")]
    ):
        row = data[key]
        result = row["contrasts"]["gold - witness"]
        lo, hi = result["ci95"]
        m = result["mean"]
        labels.append(f"{name}\n{row['files']} files, {row['tasks']} tasks")
        left.plot([lo, hi], [y] * 2, color="#166499", lw=2.2)
        left.plot(m, y, "o", ms=7, color="#166499")
        left.text(
            m,
            y + 0.18,
            f"{m:+.3f}  [{lo:+.3f}, {hi:+.3f}]",
            ha="center",
            va="bottom",
            fontsize=8.5,
        )
    left.set(
        yticks=[0, 1],
        yticklabels=labels,
        ylim=(-0.45, 1.7),
        xlim=(-0.077, 0.01),
        xlabel="Difference in ranked probability score",
    )
    right.set_title(
        "B   Flags on files rated 5", loc="left", weight="bold", fontsize=9.5, pad=15
    )
    right.set(xlim=(-0.4, 2.65), ylim=(-0.55, 2.88))
    right.axis("off")
    for x, title in enumerate(["Judge", "Raw", "After check"]):
        right.text(
            x, 2.64, title, ha="center", fontsize=9, color="#3d536b", weight="bold"
        )
    for y, (model, label) in enumerate(
        [
            ("gemini-4-carbon-high", "Carbon"),
            ("gemini-4-neon-high", "Neon"),
            ("claude-opus-5-5", "Opus"),
        ]
    ):
        cell = data["flags"][model]["all"]["high_5"]
        right.plot([-0.39, 2.55], [y + 0.48] * 2, lw=0.7, c="#c3d1db")
        for x, value in enumerate(
            [label, f"{cell['raw']}/{cell['n']}", f"{cell['filtered']}/{cell['n']}"]
        ):
            right.text(
                x,
                y,
                value,
                ha="center",
                va="center",
                fontsize=10,
                color="#15534e" if x else "#203143",
            )
    left.tick_params(labelsize=8.5)
    left.xaxis.label.set_size(9)
    left.spines[["top", "right", "left"]].set_visible(False)
    left.tick_params(axis="y", length=0)
    fig.savefig(
        OUT, bbox_inches="tight", pad_inches=0.04, metadata={"CreationDate": None}
    )
    plt.close(fig)


if __name__ == "__main__":
    main()
