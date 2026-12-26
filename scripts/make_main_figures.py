"""Draw the concrete sorting example in the ICML introduction."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

OUT = (
    Path(__file__).resolve().parents[1]
    / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_main_framework_overview.pdf"
)


def main():
    fig, ax = plt.subplots(figsize=(5, 2.48))
    ax.set(xlim=(0, 5), ylim=(0, 2.48))
    ax.axis("off")
    ax.text(
        0.1,
        2.25,
        "Does the specification rule out an empty result?",
        size=10.3,
        weight="bold",
        color="#142d46",
    )
    ax.text(0.1, 1.96, "Candidate theorem     The output is sorted.", fontsize=9.5)
    ax.plot([0.1, 4.9], [1.77] * 2, color="#9caebd", lw=0.8)
    for x, bg, fg, title, body in [
        (
            0.1,
            "#e9f2fa",
            "#164776",
            "Coverage review",
            "The reference also requires\npreserving each element.\nThe candidate omits this\nrequirement.",
        ),
        (
            2.55,
            "#e7f4ef",
            "#13584d",
            "Defect witness",
            "Return [] for every input.\nIt is always sorted, yet for\ninput [2, 1] it disagrees\nwith the target [1, 2].",
        ),
    ]:
        ax.add_patch(
            FancyBboxPatch(
                (x, 0.09),
                2.32,
                1.49,
                boxstyle="round,pad=0.025,rounding_size=0.08",
                fc=bg,
                ec="none",
            )
        )
        ax.text(x + 0.11, 1.32, title, weight="bold", fontsize=9.5, color=fg)
        ax.text(
            x + 0.11,
            1.13,
            body,
            va="top",
            linespacing=1.35,
            fontsize=8.9,
            color="#183447",
        )
    fig.savefig(
        OUT, bbox_inches="tight", pad_inches=0.02, metadata={"CreationDate": None}
    )
    plt.close(fig)


if __name__ == "__main__":
    main()
