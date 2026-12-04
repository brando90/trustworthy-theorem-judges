"""TLDR: Exp 52 headline figure — top row: human vs released LLM-judge scores (identity line) for three external benchmarks with r, mean bias and CCC; bottom row: Bland-Altman plots; writes results/fig_corr_blind_to_offset.{png,pdf}."""
from pathlib import Path
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
import sys; sys.path.insert(0, str(Path(__file__).parent))
from analyze import load_geval, load_biggen, load_hanna, metrics

RES = Path(__file__).resolve().parents[1] / "results"
want = [("SummEval/G-Eval", "consistency", "GPT-4 (G-Eval, mean of 20)"), ("HANNA", "coherence", "ChatGPT prompt 1"),
        ("BiGGen-Bench human_eval", "overall (task rubric)", "GPT-4-Turbo-04")]
pool = {(b, d, j): (h, s) for L in (load_geval, load_hanna, load_biggen) for b, d, j, h, s, _ in L()}
fig, ax = plt.subplots(2, 3, figsize=(13, 8)); rng = np.random.default_rng(0)
for k, key in enumerate(want):
    h, j = pool[key]; m = metrics(h, j, rng); jit = lambda v: v + rng.normal(0, 0.04, len(v))
    a = ax[0, k]; a.scatter(jit(h), jit(j), s=4, alpha=0.25); a.plot([1, 5], [1, 5], "k--", lw=1, label="judge = human")
    a.set_xlim(0.8, 5.2); a.set_ylim(0.8, 5.2); a.set_xlabel("human score"); a.set_ylabel("judge score")
    a.set_title(f"{key[0]}: {key[1]}\n{key[2]}", fontsize=9)
    a.text(0.03, 0.97, f"Pearson r = {m['pearson']:.2f}\nSpearman = {m['spearman']:.2f}\nmean bias = {m['bias']:+.2f} [{m['bias_lo']:+.2f}, {m['bias_hi']:+.2f}]\nLin CCC = {m['ccc']:.2f}\nICC(A,1) = {m['icc_a1']:.2f}\nn = {m['n']}",
           transform=a.transAxes, va="top", fontsize=8, bbox=dict(fc="white", alpha=0.85)); a.legend(loc="lower right", fontsize=7)
    b = ax[1, k]; d = j - h; mm = (h + j) / 2
    b.scatter(jit(mm), jit(d), s=4, alpha=0.25); b.axhline(0, color="k", lw=1)
    b.axhline(m["bias"], color="r", lw=1.5, label=f"bias {m['bias']:+.2f}")
    for v in (m["loa_lo"], m["loa_hi"]): b.axhline(v, color="r", ls=":", lw=1)
    b.set_xlabel("mean of human and judge"); b.set_ylabel("judge − human"); b.legend(fontsize=7, loc="upper right"); b.set_title("Bland–Altman (dotted: 95% limits)", fontsize=9)
fig.suptitle("Correlation is blind to offset: similar r, very different absolute agreement (released scores, $0 API)", fontsize=11)
fig.tight_layout(); RES.mkdir(exist_ok=True)
for ext in ("png", "pdf"): fig.savefig(RES / f"fig_corr_blind_to_offset.{ext}", dpi=170)
print("saved")
