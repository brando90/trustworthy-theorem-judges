#!/usr/bin/env python3
"""Exp 50 figures from results/analysis50_stage{A,B}.json. Every axis uses ax.grid(True)."""
import json, sys
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
EXP = Path(__file__).resolve().parents[1]
stage = sys.argv[1] if len(sys.argv) > 1 else "A"
r = json.loads((EXP / f"results/analysis50_stage{stage}.json").read_text())
arms = [k for k, v in r["arms"].items() if v.get("complete")]
fig, axs = plt.subplots(1, 3, figsize=(15, 4.2))
ax = axs[0]
for i, k in enumerate(arms):
    h = r["arms"][k]["hist"]["RPS"]; lo, hi = h["ci"]
    ax.errorbar(h["delta"], i, xerr=[[h["delta"] - lo], [hi - h["delta"]]], fmt="o", capsize=4, color="C0")
ax.axvline(0, color="k", lw=1); ax.set_yticks(range(len(arms))); ax.set_yticklabels([f"{k}\n{r['arms'][k]['model'][:28]}" for k in arms], fontsize=7)
ax.set_xlabel("ΔRPS judge − set-aware constant (item histograms)\n95% paired task-cluster CI"); ax.set_title("H1: beat the constant?"); ax.grid(True)
ax = axs[1]
for i, k in enumerate(arms):
    h = r["arms"][k]["heldout"]["judge_minus_human"]["RPS"]; lo, hi = h["ci"]
    ax.errorbar(h["delta"], i, xerr=[[h["delta"] - lo], [hi - h["delta"]]], fmt="s", capsize=4, color="C3")
ax.axvline(0, color="k", lw=1); ax.axvline(r["margin"], color="C3", ls="--", lw=1, label=f"margin +{r['margin']}")
ax.set_yticks(range(len(arms))); ax.set_yticklabels(arms, fontsize=7); ax.legend(fontsize=7)
ax.set_xlabel("ΔRPS judge − leave-one-rating-out human (λ=0.1)\nheld-out ratings, 95% CI"); ax.set_title("H2: within human ceiling?"); ax.grid(True)
ax = axs[2]
for i, k in enumerate(arms):
    b = r["arms"][k]["calib"]["bins"]
    ax.plot([x["mean_E"] for x in b], [x["mean_H"] for x in b], "o-", label=k, color=f"C{i}")
ax.plot([0, 5], [0, 5], "k--", lw=1); ax.set_xlim(0, 5.1); ax.set_ylim(0, 5.1)
ax.set_xlabel("judge expected FSC score (5 equal-count bins)"); ax.set_ylabel("mean human FSC rating"); ax.set_title("H3: reliability"); ax.legend(fontsize=7); ax.grid(True)
fig.suptitle(f"Exp 50 Stage {stage}: zero-fit frontier FSC judges vs human FSC ratings ({r['n_items']} items, {r['n_ratings']} ratings)", fontsize=10)
fig.tight_layout(); fig.savefig(EXP / f"results/fig50_stage{stage}.png", dpi=150)
print("ok")
