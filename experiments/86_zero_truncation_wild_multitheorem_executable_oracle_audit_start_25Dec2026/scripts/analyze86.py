#!/usr/bin/env python3
"""Analyze Experiment 86: Zero-Truncation Wild Multi-Theorem Audit + Isolated Executable Python Oracle.

Computes:
  - H86a: Item-histogram RPS vs LOTO constant (10,000-draw task-cluster bootstrap 95% CI) + CE + TVD
  - H86b: Isolated Python oracle verification (`PY_DISAGREE_VERIFIED` / `STATEMENT_DEFECT_VERIFIED` vs `UNRESOLVED`)
    and 50,000-draw permutation test (Holm m=3) for human-rating separation (Delta Human < 0)
Writes summary86.json, results.md, vector PDF figure, and Mega Tech Report fragment.
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from sandbox_oracle86 import verify_wild_witness

E86 = Path(__file__).resolve().parents[1]
ROOT = E86.parents[1]
RES = E86 / "results"
FIG_OUT = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/figures/fig_exp86_zero_truncation_wild_oracle.pdf"
MTR_OUT = ROOT / "paper_latex/mega_tech_report/results/86_zero_truncation_wild_multitheorem_executable_oracle_audit.tex"
MODELS = ["claude-opus-5-5", "gemini-4-neon-high", "gemini-4-carbon-high"]
SEED = 2026122586


def rps_hist(q: np.ndarray, h: np.ndarray) -> float:
    return float(np.mean((np.cumsum(q)[:-1] - np.cumsum(h)[:-1]) ** 2))


def ce_hist(q: np.ndarray, h: np.ndarray, eps: float = 1e-6) -> float:
    qc = np.clip(q, eps, 1.0)
    qc = qc / qc.sum()
    return float(-np.sum(h * np.log(qc)))


def tvd_hist(q: np.ndarray, h: np.ndarray) -> float:
    return float(0.5 * np.sum(np.abs(q - h)))


def ratings_to_hist(ratings: list[float]) -> np.ndarray:
    h = np.zeros(6, dtype=float)
    for r in ratings:
        idx = int(round(r))
        idx = max(0, min(5, idx))
        h[idx] += 1.0
    return h / h.sum()


def task_cluster_boot_ci(task_vals: dict[str, list[float]], seed: int, n_boot: int = 10000) -> list[float]:
    tids = sorted(task_vals.keys())
    t_means = np.array([np.mean(task_vals[t]) for t in tids])
    # Item-equal weighting via resampling tasks
    rng = np.random.default_rng(seed)
    n_t = len(tids)
    all_items = [v for t in tids for v in task_vals[t]]
    pt = float(np.mean(all_items))
    boots = []
    for _ in range(n_boot):
        draw = rng.integers(0, n_t, size=n_t)
        vals = [v for idx in draw for v in task_vals[tids[idx]]]
        boots.append(np.mean(vals))
    return [pt, float(np.quantile(boots, 0.025)), float(np.quantile(boots, 0.975))]


def perm_test_diff_lt0(flagged: np.ndarray, scores: np.ndarray, seed: int, n_perm: int = 50000) -> tuple[float, float, float, float]:
    n_f = int(flagged.sum())
    if n_f == 0 or n_f == len(flagged):
        return float("nan"), float("nan"), float("nan"), 1.0
    mf = float(scores[flagged].mean())
    mu = float(scores[~flagged].mean())
    obs = mf - mu
    rng = np.random.default_rng(seed)
    cnt = 0
    for _ in range(n_perm):
        perm = rng.permutation(flagged)
        if float(scores[perm].mean() - scores[~perm].mean()) <= obs + 1e-15:
            cnt += 1
    return mf, mu, obs, float((1 + cnt) / (n_perm + 1))


def holm(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = np.argsort(pvals)
    adj = np.zeros(m)
    running = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, pvals[idx] * (m - rank))
        running = max(running, val)
        adj[idx] = running
    return [float(x) for x in adj]


def main():
    slice40 = json.loads((RES / "wild_slice40.json").read_text())
    st1 = json.loads((RES / "stage1_wild100_untruncated.json").read_text())
    # Both slice40-LOTO and full100-LOTO constant forecasts (AMENDMENT_01 Plan QA fix)
    hists = {it["item_id"]: ratings_to_hist(it["ratings"]) for it in slice40}
    full100_hists = {it["item_id"]: ratings_to_hist(it["ratings"]) for it in st1["items"]}
    loto_const = {}
    full100_loto_const = {}
    for it in slice40:
        other = [hists[o["item_id"]] for o in slice40 if o["task"] != it["task"]]
        loto_const[it["item_id"]] = np.mean(other, axis=0)
        other100 = [full100_hists[o["item_id"]] for o in st1["items"] if o["task"] != it["task"]]
        full100_loto_const[it["item_id"]] = np.mean(other100, axis=0)

    receipts = []
    by_model = {}
    p_sep_raw = []

    for mi, m in enumerate(MODELS):
        pfile = RES / f"preds86_{m}.jsonl"
        rows = {}
        for ln in pfile.read_text().splitlines():
            if ln.strip():
                r = json.loads(ln)
                if r.get("status") == "ok":
                    rows[r["item_id"]] = r
        assert len(rows) == 40, f"{m}: expected 40 ok preds, got {len(rows)}"

        rps_by_t, const_by_t, drps_by_t, drps100_by_t = {}, {}, {}, {}
        ce_list, tvd_list = [], []
        flagged_arr, human_arr, task_arr = [], [], []
        raw_def_low = raw_def_high = ver_low = ver_high = 0
        status_counts = {}

        for it in slice40:
            iid, tid = it["item_id"], it["task"]
            pr = rows[iid]
            vr = verify_wild_witness(it, pr)
            receipts.append(dict(model=m, item_id=iid, task=tid, stratum=it["stratum"], mean_human=it["mean_human"], raw_verdict=pr["verdict"], **vr))
            status_counts[vr["status"]] = status_counts.get(vr["status"], 0) + 1

            q = np.array(pr["probs"], dtype=float)
            h = hists[iid]
            c = loto_const[iid]
            c100 = full100_loto_const[iid]
            rq = rps_hist(q, h)
            rc = rps_hist(c, h)
            rc100 = rps_hist(c100, h)
            rps_by_t.setdefault(tid, []).append(rq)
            const_by_t.setdefault(tid, []).append(rc)
            drps_by_t.setdefault(tid, []).append(rq - rc)
            drps100_by_t.setdefault(tid, []).append(rq - rc100)
            ce_list.append(ce_hist(q, h))
            tvd_list.append(tvd_hist(q, h))

            flagged_arr.append(bool(vr["flagged"]))
            human_arr.append(float(it["mean_human"]))
            task_arr.append(tid)
            if it["stratum"] == "low":
                if pr["verdict"] == "defective":
                    raw_def_low += 1
                if vr["flagged"]:
                    ver_low += 1
            else:
                if pr["verdict"] == "defective":
                    raw_def_high += 1
                if vr["flagged"]:
                    ver_high += 1

        mf, mu, obs, pval = perm_test_diff_lt0(np.array(flagged_arr), np.array(human_arr), SEED + 100 + mi)
        # Task-cluster bootstrap 95% CI on Delta Human (AMENDMENT_01 Plan QA fix)
        uniq_tasks = sorted(set(task_arr))
        by_t_idx = {t: [i for i, x in enumerate(task_arr) if x == t] for t in uniq_tasks}
        rng_b = np.random.default_rng(SEED + 400 + mi)
        f_np, h_np = np.array(flagged_arr), np.array(human_arr)
        dh_boots = []
        for _ in range(10000):
            draw = rng_b.integers(0, len(uniq_tasks), size=len(uniq_tasks))
            idxs = [i for d in draw for i in by_t_idx[uniq_tasks[d]]]
            fb, hb = f_np[idxs], h_np[idxs]
            if fb.any() and (~fb).any():
                dh_boots.append(float(hb[fb].mean() - hb[~fb].mean()))
        dh_ci = [float(np.quantile(dh_boots, 0.025)), float(np.quantile(dh_boots, 0.975))] if len(dh_boots) >= 100 else None
        p_sep_raw.append(pval)
        drps_ci = task_cluster_boot_ci(drps_by_t, SEED + 200 + mi)
        drps100_ci = task_cluster_boot_ci(drps100_by_t, SEED + 250 + mi)
        by_model[m] = dict(
            rps=task_cluster_boot_ci(rps_by_t, SEED + 300 + mi),
            const_rps=float(np.mean([v for vs in const_by_t.values() for v in vs])),
            drps_vs_const=drps_ci,
            drps_vs_full100_const=drps100_ci,
            ce=float(np.mean(ce_list)),
            tvd=float(np.mean(tvd_list)),
            h86a_beats_const=bool(drps_ci[2] < 0.0),
            raw_def_low=f"{raw_def_low}/20", raw_def_high=f"{raw_def_high}/20",
            verified_low=f"{ver_low}/20", verified_high=f"{ver_high}/20",
            verified_low_n=ver_low, verified_high_n=ver_high,
            mean_human_flagged=None if np.isnan(mf) else round(mf, 4),
            mean_human_unflagged=None if np.isnan(mu) else round(mu, 4),
            delta_human=None if np.isnan(obs) else round(obs, 4),
            delta_human_task_boot_ci=dh_ci,
            perm_p=pval,
            status_counts=status_counts,
        )

    h_sep = holm(p_sep_raw)
    for mi, m in enumerate(MODELS):
        by_model[m]["holm_human_p"] = h_sep[mi]
        by_model[m]["h86b_confirmed_model"] = bool(
            by_model[m]["delta_human"] is not None and by_model[m]["delta_human"] < 0 and h_sep[mi] < 0.05
        )

    (RES / "witness_receipts86.jsonl").write_text("\n".join(json.dumps(r) for r in receipts) + "\n")
    summary = dict(
        n_wild_total=100,
        total_theorems_visible=st1["total_theorems_visible"],
        n_files_truncated=0,
        n_slice=40,
        same_task_controls=sum(1 for it in slice40 if it["same_task_control"]),
        h86a_confirmed=sum(by_model[m]["h86a_beats_const"] for m in MODELS) >= 2,
        h86b_confirmed=sum(by_model[m]["h86b_confirmed_model"] for m in MODELS) >= 2,
        by_model=by_model,
    )
    (RES / "summary86.json").write_text(json.dumps(summary, indent=2) + "\n")

    md = [
        "# Experiment 86 Results — Zero-Truncation Full-Signature Wild Multi-Theorem Audit + Isolated Executable Python Oracle (`N = 100` Wild Files, `N = 40` Slice)",
        "",
        f"- **Date:** 12-25-2026 | **Spend:** `$0.00` (`120/120` valid zero-truncation calls across 3 frontier models; **ZERO human gold Lean specification**; **ZERO theorem truncation** — all `{st1['total_theorems_visible']}/{st1['total_theorems_visible']}` theorems across `100/100` wild files visible; `{summary['same_task_controls']}/20` same-task `5.0` controls).",
        f"- **Stage 1 Statement-Only Audit (`100` wild files):** `{st1['n_files_stmt_vacuous_true']}/100` files with statement-level vacuous `: True`, `{st1['n_files_stmt_axiom']}/100` custom `axiom`, `{st1['n_files_proof_only_sorry']}/100` proof-body-only `sorry` (kept distinct from statement defects).",
        f"- **Verdicts:** `H86a`={'CONFIRMED' if summary['h86a_confirmed'] else 'NOT_CONFIRMED'}, `H86b`={'CONFIRMED' if summary['h86b_confirmed'] else 'NOT_CONFIRMED'}.",
        "- **Claim boundary:** `PY_DISAGREE_VERIFIED` certifies isolated executable Python disagreement (`source.py(x) != f_bug(x)` with `pre(x) == True`), NOT a Lean 4.22.0 kernel proof over the wild file.",
        "",
        "| Model | 6-Bin RPS [95% CI] | `ΔRPS` vs slice40 / full100 LOTO | CE / TVD | Raw Def (Low / High) | Py-Disagree Filtered (Low / High) | Mean Human (Flag / Unflag) | `ΔHuman` [Task-Boot 95% CI] (Holm `p`) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        r = by_model[m]
        dh = "n/a" if r["delta_human"] is None else f"{r['delta_human']:+.3f}"
        dh_ci_s = "n/a" if not r["delta_human_task_boot_ci"] else f"[{r['delta_human_task_boot_ci'][0]:+.3f}, {r['delta_human_task_boot_ci'][1]:+.3f}]"
        mh = "n/a" if r["mean_human_flagged"] is None else f"{r['mean_human_flagged']:.3f} / {r['mean_human_unflagged']:.3f}"
        md.append(
            f"| `{m}` | {r['rps'][0]:.4f} [{r['rps'][1]:.4f}, {r['rps'][2]:.4f}] | "
            f"{r['drps_vs_const'][0]:+.4f} [{r['drps_vs_const'][1]:+.4f}, {r['drps_vs_const'][2]:+.4f}] / {r['drps_vs_full100_const'][0]:+.4f} | "
            f"{r['ce']:.3f} / {r['tvd']:.3f} | {r['raw_def_low']} / {r['raw_def_high']} | {r['verified_low']} / {r['verified_high']} | {mh} | {dh} {dh_ci_s} ({r['holm_human_p']:.4f}) |"
        )
    (E86 / "results.md").write_text("\n".join(md) + "\n")

    # Vector figure
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.4))
    fig.subplots_adjust(wspace=0.28)
    labels = ["Claude Opus 5.5", "Gemini 4 Neon", "Gemini 4 Carbon"]
    x = np.arange(len(MODELS))
    w = 0.34
    rps_vals = [by_model[m]["rps"][0] for m in MODELS]
    const_val = by_model[MODELS[0]]["const_rps"]
    ax1.bar(x, rps_vals, 0.45, color="#2b6cb0", label="Zero-Truncation Ref-Free RPS")
    ax1.axhline(const_val, color="#d95f02", linestyle="--", linewidth=1.4, label=f"LOTO Constant ({const_val:.4f})")
    for i, v in enumerate(rps_vals):
        ax1.text(i, v + 0.003, f"{v:.4f}", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    ax1.set_xticks(x); ax1.set_xticklabels(labels, fontsize=8.0)
    ax1.set_ylabel("Item-Histogram RPS (lower is better)")
    ax1.set_ylim(0, max(max(rps_vals), const_val) * 1.25)
    ax1.set_title("(a) Zero-Truncation Ref-Free Ordinal RPS (N=40)", fontsize=9.1)
    ax1.legend(fontsize=7.2, loc="upper right")
    ax1.grid(axis="y", alpha=0.3)

    v_low = [100.0 * by_model[m]["verified_low_n"] / 20.0 for m in MODELS]
    v_hi = [100.0 * by_model[m]["verified_high_n"] / 20.0 for m in MODELS]
    ax2.bar(x - w / 2, v_low, w, label="Low-Rated Wild (<=4.5, /20)", color="#7570b3")
    ax2.bar(x + w / 2, v_hi, w, label="High-Rated 5.0 Controls (/20)", color="#d95f02")
    for i in range(3):
        ax2.text(i - w / 2, v_low[i] + 1.5, by_model[MODELS[i]]["verified_low"], ha="center", va="bottom", fontsize=7.6)
        ax2.text(i + w / 2, v_hi[i] + 1.5, by_model[MODELS[i]]["verified_high"], ha="center", va="bottom", fontsize=7.6)
    ax2.set_xticks(x); ax2.set_xticklabels(labels, fontsize=8.0)
    ax2.set_ylabel("Python-Disagreement Filter Rate (%)")
    ax2.set_ylim(0, 115)
    ax2.set_title("(b) Python-Disagreement Witness Filter (N=40)", fontsize=9.1)
    ax2.legend(fontsize=7.2, loc="upper right")
    ax2.grid(axis="y", alpha=0.3)

    FIG_OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_OUT, bbox_inches="tight")
    plt.close(fig)

    rows_tex = []
    for m in MODELS:
        r = by_model[m]
        dh = "n/a" if r["delta_human"] is None else f"${r['delta_human']:+.3f}$"
        rows_tex.append(
            f"\\texttt{{{m}}} & {r['rps'][0]:.4f} & ${r['drps_vs_const'][0]:+.4f}$ [{r['drps_vs_const'][1]:+.4f}, {r['drps_vs_const'][2]:+.4f}] & "
            f"{r['verified_low']} & {r['verified_high']} & {dh} ($p={r['holm_human_p']:.4f}$) \\\\"
        )
    MTR_OUT.write_text(
        "%% title: Zero-truncation full-signature wild multi-theorem audit and isolated executable Python oracle (12-25-2026)\n"
        "%% result-date: 12-25-2026\n"
        "%% result-time: 17:45\n"
        "%% experiment: 86_zero_truncation_wild_multitheorem_executable_oracle_audit_start_25Dec2026\n"
        f"%% headline: ZERO theorem truncation across 100 wild agent Lean files ({st1['total_theorems_visible']}/{st1['total_theorems_visible']} theorems visible) + isolated executable Python oracle on stratified N=40 wild slice (120/120 valid reference-free calls, $0.00): H86a={'CONFIRMED' if summary['h86a_confirmed'] else 'NOT_CONFIRMED'}, H86b={'CONFIRMED' if summary['h86b_confirmed'] else 'NOT_CONFIRMED'}.\n\n"
        "\\subsection*{Bottom line}\n"
        f"Experiment~86 removes Experiment~82's truncation and zero-execution limitations by extracting all ${st1['total_theorems_visible']}/{st1['total_theorems_visible']}$ theorem signatures across all $100$ wild agent-generated Lean files (zero files truncated, separating statement defects from proof-body \\texttt{{sorry}}) and evaluating $120/120$ reference-free calls across $3$ frontier models on a stratified $N=40$ slice ($20$ low-rated vs.\\ $20$ $5.0$-rated controls, ${summary['same_task_controls']}/20$ same-task).\n\n"
        "\\subsection*{Results ($N=40$ Zero-Truncation Wild Slice, $120/120$ Reference-Free Calls)}\n"
        "\\FitWidth{\\begin{tabular}{@{}l r r r r r@{}}\n\\toprule\n"
        "Model & 6-Bin RPS & $\\Delta$RPS vs.\\ Const [95\\% CI] & Ver.\\ Low (/20) & Ver.\\ High (/20) & $\\Delta$Human (Holm $p$) \\\\ \\midrule\n"
        + "\n".join(rows_tex) + "\n\\bottomrule\n\\end{tabular}}\n"
    )
    print("EXP86_ANALYZE_OK")
    print((E86 / "results.md").read_text())


if __name__ == "__main__":
    main()
