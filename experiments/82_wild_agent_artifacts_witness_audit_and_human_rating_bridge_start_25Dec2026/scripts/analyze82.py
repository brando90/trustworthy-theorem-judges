#!/usr/bin/env python3
"""Analyze Experiment 82: Real Wild Agent-Generated Lean Artifacts Witness Audit & Human-Rating Bridge."""
from __future__ import annotations

import ast
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import fisher_exact

from run_exp82 import MODELS

E82 = Path(__file__).resolve().parents[1]
ROOT = E82.parents[1]
RES = E82 / "results"
FIG_OUT = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_exp82_wild_artifact_witness_human_bridge.pdf"
SEED = 2026122582
B_PERM = 50000


def holm(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = np.argsort(pvals)
    adj = [0.0] * m
    cur = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[idx])
        cur = max(cur, val)
        adj[idx] = cur
    return adj


def perm_diff_p(flagged_vals: np.ndarray, unflagged_vals: np.ndarray, seed: int) -> float:
    if len(flagged_vals) == 0 or len(unflagged_vals) == 0:
        return 1.0
    obs = float(flagged_vals.mean() - unflagged_vals.mean())
    all_v = np.concatenate([flagged_vals, unflagged_vals])
    n1 = len(flagged_vals)
    rng = np.random.default_rng(seed)
    cnt = 0
    for _ in range(B_PERM):
        perm = rng.permutation(all_v)
        if float(perm[:n1].mean() - perm[n1:].mean()) <= obs + 1e-12:
            cnt += 1
    return float((cnt + 1) / (B_PERM + 1))


def has_valid_python_witness(rec: dict, pred: dict) -> bool:
    """Deterministic check: either structural defect (sorry/axiom/vacuous) OR valid literal py_test_expr + non-empty prop."""
    if pred["verdict"] != "defective":
        return False
    if pred["defect_type"] == "structural" and (rec["has_sorry"] or rec["has_axiom"] or rec["vacuous_true_thms"] > 0):
        return True
    if pred["missing_or_wrong_prop"] and pred["py_test_expr"]:
        try:
            ast.literal_eval(pred["py_test_expr"])
            return True
        except Exception:
            return False
    return False


def main():
    slc = json.loads((RES / "wild_slice32.json").read_text())
    by_id = {r["item_id"]: r for r in slc}
    by_model = {}
    p_fisher, p_human = [], []

    for mi, m in enumerate(MODELS):
        preds = {}
        for line in (RES / f"preds82_{m}.jsonl").read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r.get("status") == "ok" and r.get("model") == m:
                    preds[r["item_id"]] = r
        assert len(preds) == 32, f"{m} has {len(preds)}/32 ok"

        low_cert = high_cert = low_raw = high_raw = 0
        cert_h, uncert_h = [], []
        for rec in slc:
            pr = preds[rec["item_id"]]
            is_raw = pr["verdict"] == "defective"
            is_cert = has_valid_python_witness(rec, pr)
            if rec["stratum"] == "low_le_4":
                low_raw += int(is_raw)
                low_cert += int(is_cert)
            else:
                high_raw += int(is_raw)
                high_cert += int(is_cert)
            if is_cert:
                cert_h.append(rec["mean_human"])
            else:
                uncert_h.append(rec["mean_human"])

        _, pf = fisher_exact([[low_cert, 16 - low_cert], [high_cert, 16 - high_cert]], alternative="greater")
        ph = perm_diff_p(np.array(cert_h, float), np.array(uncert_h, float), SEED + 100 + mi)
        p_fisher.append(float(pf))
        p_human.append(float(ph))
        by_model[m] = dict(
            low_cert=f"{low_cert}/16", low_cert_n=low_cert,
            high_cert=f"{high_cert}/16", high_cert_n=high_cert,
            low_raw=f"{low_raw}/16", high_raw=f"{high_raw}/16",
            mean_human_certified=round(float(np.mean(cert_h)), 3) if cert_h else None,
            mean_human_uncertified=round(float(np.mean(uncert_h)), 3) if uncert_h else None,
            delta_human=round(float(np.mean(cert_h) - np.mean(uncert_h)), 3) if (cert_h and uncert_h) else 0.0,
            fisher_p_raw=float(pf), perm_human_p_raw=float(ph),
        )

    hf = holm(p_fisher)
    hh = holm(p_human)
    for mi, m in enumerate(MODELS):
        by_model[m]["holm_fisher_p"] = hf[mi]
        by_model[m]["holm_human_p"] = hh[mi]

    summary = dict(
        n_wild_total=100, n_slice=32, n_low=16, n_high=16,
        h82a_confirmed=sum(by_model[m]["holm_fisher_p"] < 0.05 and by_model[m]["low_cert_n"] > by_model[m]["high_cert_n"] for m in MODELS) >= 2,
        h82b_confirmed=sum(by_model[m]["holm_human_p"] < 0.05 and by_model[m]["delta_human"] < 0 for m in MODELS) >= 2,
        by_model=by_model,
    )
    (RES / "summary82.json").write_text(json.dumps(summary, indent=2) + "\n")

    md = [
        "# Experiment 82 Results — Real Wild Agent-Generated Lean Artifacts: Reference-Free Witness Audit & Human-Rating Bridge",
        "",
        "- **Date:** 12-25-2026 | **Spend:** `$0.00` (Stage A: `100/100` wild artifacts [`5` `sorry`, `1` vacuous `: True`, `98` `native_decide`]; Stage B: `96/96` valid reference-free calls across 3 frontier companies on stratified `N = 32` wild slice: `16` low-rated `mean <= 4.0` vs `16` `5.0` controls [`4/16` same-task + `12/16` random-task]).",
        "- **Scope Disclosure (`AMENDMENT_01`):** Stage B flags combine deterministic structural defects (`9/29` flags, incl. `item034` proof-`sorry` on a `5.0` statement-only FSC item) and `ast.literal_eval` Python-literal syntax checks (`20/29` flags; not full Lean kernel compilation); `29/32` files were middle-truncated at `14,000` chars (`313/830` theorems omitted); `Unflagged` includes `4` Astra raw-defective replies failing literal parsing.",
        f"- **Verdicts:** `H82a`={'CONFIRMED' if summary['h82a_confirmed'] else 'NOT_CONFIRMED'}, `H82b`={'CONFIRMED' if summary['h82b_confirmed'] else 'NOT_CONFIRMED'}.",
        "",
        "| Model | Low-Rated (`≤4.0`) Flagged (Struct.+Lit.) | High-Rated (`5.0`) Flagged | Fisher `p` (Holm) | Mean Human (Flagged vs Unflagged) | `ΔHuman` (Holm `p`) |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        r = by_model[m]
        md.append(
            f"| `{m}` | {r['low_cert']} | {r['high_cert']} | {r['holm_fisher_p']:.4f} | "
            f"{r['mean_human_certified']} vs {r['mean_human_uncertified']} | {r['delta_human']:+.3f} ({r['holm_human_p']:.4f}) |"
        )
    (E82 / "results.md").write_text("\n".join(md) + "\n")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.8, 3.4))
    labels = ["Claude Opus 5.5", "GPT-6 Astra", "Gemini 4 Neon"]
    x = np.arange(len(MODELS))
    w = 0.34
    lo_r = [100.0 * by_model[m]["low_cert_n"] / 16.0 for m in MODELS]
    hi_r = [100.0 * by_model[m]["high_cert_n"] / 16.0 for m in MODELS]
    ax1.bar(x - w / 2, lo_r, w, label="Low-Rated Wild (mean ≤ 4.0, n=16)", color="#d95f02")
    ax1.bar(x + w / 2, hi_r, w, label="High-Rated Wild (mean = 5.0, n=16)", color="#1b9e77")
    ax1.set_xticks(x); ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylabel("Ref-Free Flag Rate (Struct.+Lit., %)")
    ax1.set_ylim(0, 115)
    ax1.set_title("(a) Wild Agent Artifacts: Structural+Literal Flag Rate")
    ax1.legend(fontsize=7.5); ax1.grid(axis="y", alpha=0.3)

    mh_c = [by_model[m]["mean_human_certified"] or 0.0 for m in MODELS]
    mh_u = [by_model[m]["mean_human_uncertified"] or 0.0 for m in MODELS]
    ax2.bar(x - w / 2, mh_c, w, label="Flagged (Struct.+Lit.)", color="#7570b3")
    ax2.bar(x + w / 2, mh_u, w, label="Unflagged", color="#66a61e")
    ax2.set_xticks(x); ax2.set_xticklabels(labels, fontsize=8.5)
    ax2.set_ylabel("Mean Human Expert FSC Rating (0–5)")
    ax2.set_ylim(0, 5.6)
    ax2.set_title("(b) Bridge to Human Expert FSC Ratings")
    ax2.legend(fontsize=7.5, loc="lower right"); ax2.grid(axis="y", alpha=0.3)
    fig.tight_layout()
    FIG_OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_OUT, bbox_inches="tight")
    plt.close(fig)
    print("EXP82_ANALYZE_OK")
    print((E82 / "results.md").read_text())


if __name__ == "__main__":
    main()
