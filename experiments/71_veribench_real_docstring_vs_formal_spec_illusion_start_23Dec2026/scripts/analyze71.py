#!/usr/bin/env python3
"""Exp 71 Statistical Analyzer & results.md Generator (real VB256 subtle defects M1 vs M2)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
from scipy.stats import binomtest, pearsonr, spearmanr
from sklearn.metrics import roc_auc_score

E71 = Path(__file__).resolve().parents[1]
ROOT = E71.parents[1]
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from analyze68 import clip_ce, ece_10bin, exact_signflip_p, fmt_num, fmt_signed, holm_adjust  # noqa: E402

RES = E71 / "results"
SEED = 2026122371
B_BOOT = 10000
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
CONST_P = 1.0 / 3.0  # 1 control (y=1) and 2 defects (y=0) per task -> const RPS = 2/9 = 0.2222


def boot_ci(vals: np.ndarray, seed: int = SEED, B: int = B_BOOT):
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(vals), size=(B, len(vals)))
    means = np.mean(vals[idx], axis=1)
    return [float(np.mean(vals)), float(np.quantile(means, 0.025)), float(np.quantile(means, 0.975))]


def load_preds(model: str, expected_shas: dict[str, str]):
    path = RES / f"preds71_{model}.jsonl"
    out = {"M1": {}, "M2": {}}
    att = 0
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue
        att += 1
        rid = r.get("req_id")
        if r.get("status") == "ok" and r.get("p") is not None and rid in expected_shas and r.get("prompt_sha256") == expected_shas[rid]:
            if r["item_id"] not in out[r["mode"]]:
                out[r["mode"]][r["item_id"]] = float(r["p"])
    return out, att


def mode_stats(bank: list[dict], pmap: dict[str, float], tasks: list[str]) -> dict:
    if len(pmap) / len(bank) < 0.95:
        raise RuntimeError(f"Fail-closed missing guard: {len(pmap)}/{len(bank)} < 95%")
    byt = {t: [] for t in tasks}
    for c in bank:
        byt[c["task_id"]].append(c)
    t_rps, t_ce6, t_ce3, t_ce9, t_const_rps = [], [], [], [], []
    ps_all, ys_all = [], []
    det_uns, det_inc, fa_rew = [], [], []
    for tid in tasks:
        present = [c for c in byt[tid] if c["id"] in pmap]
        t_rps.append(float(np.mean([(pmap[c["id"]] - c["y"]) ** 2 for c in present])))
        t_const_rps.append(float(np.mean([(CONST_P - c["y"]) ** 2 for c in present])))
        t_ce6.append(float(np.mean([clip_ce(pmap[c["id"]], c["y"], 1e-6) for c in present])))
        t_ce3.append(float(np.mean([clip_ce(pmap[c["id"]], c["y"], 1e-3) for c in present])))
        t_ce9.append(float(np.mean([clip_ce(pmap[c["id"]], c["y"], 1e-9) for c in present])))
        for c in present:
            p, y = pmap[c["id"]], c["y"]
            ps_all.append(p); ys_all.append(y)
            if c["variant"] == "subtle_unsound":
                det_uns.append(int(p < 0.5))
            elif c["variant"] == "subtle_incomplete":
                det_inc.append(int(p < 0.5))
            else:
                fa_rew.append(int(p < 0.5))
    r_arr, c_arr = np.array(t_rps), np.array(t_ce6)
    d_const = r_arr - np.array(t_const_rps)
    ps_np, ys_np = np.array(ps_all), np.array(ys_all)
    nonconst = len(set(ps_np.tolist())) > 1 and float(np.ptp(ps_np)) > 1e-12
    rho = float(spearmanr(ps_np, ys_np).statistic) if nonconst else None
    pear = float(pearsonr(ps_np, ys_np).statistic) if nonconst else None
    if rho is not None and not np.isfinite(rho):
        rho = None
    if pear is not None and not np.isfinite(pear):
        pear = None
    return dict(
        n_valid=len(ps_all), n_total=len(bank),
        rps=boot_ci(r_arr),
        drps_vs_const=boot_ci(d_const),
        p_vs_const=exact_signflip_p(d_const)["p"],
        ce6=boot_ci(c_arr), ce3=float(np.mean(t_ce3)), ce9=float(np.mean(t_ce9)),
        ece=ece_10bin(ps_np, ys_np),
        auroc=float(roc_auc_score(ys_np, ps_np)),
        spearman=rho, pearson=pear,
        det_unsound_k=int(sum(det_uns)), det_unsound_n=len(det_uns),
        det_incomplete_k=int(sum(det_inc)), det_incomplete_n=len(det_inc),
        fa_rewrite_k=int(sum(fa_rew)), fa_rewrite_n=len(fa_rew),
        task_rps=r_arr.tolist(), task_ce6=c_arr.tolist(),
    )


def main():
    import run_judges71 as rj71
    bank = json.loads((RES / "bank71.json").read_text())
    rec = json.loads((RES / "lean71_receipt.json").read_text())
    gate = json.loads((RES / "gate71_round1.json").read_text())
    expected_shas = {r["req_id"]: rj71.sha_bytes(r["prompt"].encode()) for r in rj71.build_queue()}
    tasks = sorted({c["task_id"] for c in bank})

    summary = dict(
        n_tasks=len(tasks), n_items=len(bank),
        lean_axioms=rec["axioms_observed"],
        gate_verdict=gate["verdict"],
        edit_sim_auroc=gate["auroc_edit_sim_all"],
        edit_sim_loto_rps=gate["edit_sim_loto_rps"],
        const_rps=2.0 / 9.0,
        models={}, contrasts={},
    )
    all_preds = {}
    for m in MODELS:
        pm, att = load_preds(m, expected_shas)
        all_preds[m] = pm
        summary["models"][m] = {
            "attempts_logged": att,
            "M1": mode_stats(bank, pm["M1"], tasks),
            "M2": mode_stats(bank, pm["M2"], tasks),
        }

    # Holm across m=3 for M2 vs const and M2 - M1
    h_m2_const = holm_adjust([summary["models"][m]["M2"]["p_vs_const"] for m in MODELS])
    h_m1_const = holm_adjust([summary["models"][m]["M1"]["p_vs_const"] for m in MODELS])
    for i, m in enumerate(MODELS):
        summary["models"][m]["M2"]["holm_vs_const"] = h_m2_const[i]
        summary["models"][m]["M1"]["holm_vs_const"] = h_m1_const[i]

    # H71b paired task-level detection gap (det_unsound - det_incomplete) & H71a paired vs edit-sim
    edit_task_rps = gate.get("edit_sim_task_rps", {})
    byt = {t: [c for c in bank if c["task_id"] == t] for t in tasks}
    h71b_rows, h71a_edit_rows = [], []
    for m in MODELS:
        p1, p2 = all_preds[m]["M1"], all_preds[m]["M2"]
        # H71b on M1: paired (det_unsound - det_incomplete) per task
        gap_m1 = []
        for t in tasks:
            u_it = next(c for c in byt[t] if c["variant"] == "subtle_unsound")
            i_it = next(c for c in byt[t] if c["variant"] == "subtle_incomplete")
            if u_it["id"] in p1 and i_it["id"] in p1:
                gap_m1.append(float(int(p1[u_it["id"]] < 0.5) - int(p1[i_it["id"]] < 0.5)))
        g_arr = np.array(gap_m1)
        h71b_rows.append(dict(model=m, n_tasks=len(gap_m1), gap_uns_minus_inc=boot_ci(g_arr), p_gap=exact_signflip_p(g_arr)["p"]))
        # H71a M2 vs edit-sim paired per complete task
        comp2 = [t for t in tasks if all(c["id"] in p2 for c in byt[t]) and t in edit_task_rps]
        d_ed = np.array([float(np.mean([(p2[c["id"]] - c["y"]) ** 2 for c in byt[t]])) - edit_task_rps[t] for t in comp2])
        h71a_edit_rows.append(dict(model=m, n_tasks=len(comp2), drps_vs_edit=boot_ci(d_ed), p_vs_edit=exact_signflip_p(d_ed)["p"]))
    hb_h = holm_adjust([r["p_gap"] for r in h71b_rows])
    he_h = holm_adjust([r["p_vs_edit"] for r in h71a_edit_rows])
    for i in range(len(MODELS)):
        h71b_rows[i]["holm_gap"] = hb_h[i]
        h71a_edit_rows[i]["holm_vs_edit"] = he_h[i]
    summary["contrasts"]["h71b_m1_unsound_minus_incomplete"] = h71b_rows
    summary["contrasts"]["h71a_m2_vs_edit_sim"] = h71a_edit_rows

    # H71c: M2 - M1 strictly over complete tasks
    pr, pc, rows = [], [], []
    for m in MODELS:
        p1, p2 = all_preds[m]["M1"], all_preds[m]["M2"]
        comp = [t for t in tasks if all(c["id"] in p1 and c["id"] in p2 for c in byt[t])]
        dr = np.array([float(np.mean([(p2[c["id"]] - c["y"]) ** 2 - (p1[c["id"]] - c["y"]) ** 2 for c in byt[t]])) for t in comp])
        dc = np.array([float(np.mean([clip_ce(p2[c["id"]], c["y"], 1e-6) - clip_ce(p1[c["id"]], c["y"], 1e-6) for c in byt[t]])) for t in comp])
        sfr, sfc = exact_signflip_p(dr), exact_signflip_p(dc)
        pr.append(sfr["p"]); pc.append(sfc["p"])
        rows.append(dict(model=m, n_complete_tasks=len(comp), drps=boot_ci(dr), p_rps=sfr["p"], dce=boot_ci(dc), p_ce=sfc["p"]))
    hr, hc = holm_adjust(pr), holm_adjust(pc)
    for i, r in enumerate(rows):
        r["holm_rps"], r["holm_ce"] = hr[i], hc[i]
    summary["contrasts"]["h71c_m2_minus_m1"] = rows

    h71a_hits = [
        m for i, m in enumerate(MODELS)
        if summary["models"][m]["M2"]["drps_vs_const"][0] < 0 and summary["models"][m]["M2"]["holm_vs_const"] < 0.05
        and h71a_edit_rows[i]["drps_vs_edit"][0] < 0 and h71a_edit_rows[i]["holm_vs_edit"] < 0.05
    ]
    summary["verdicts"] = dict(
        h71a="CONFIRMED" if len(h71a_hits) >= 2 else "NOT_CONFIRMED",
        h71a_models=h71a_hits,
    )
    (RES / "summary71.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    tot_att = sum(summary["models"][m]["attempts_logged"] for m in MODELS)
    n_domains = len({c["domain"] for c in bank})
    md = [
        "# Experiment 71 Results — Real VeriBench VB256 Subtle Single-Obligation Defects (Mathlib-Verified & SequenceMatcher-Gated)",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        f"- **Bank:** `N = {len(tasks)}` real kernel-clean VB256 tasks across {n_domains} domains (`{len(bank)}` specs; `288` distinct model-request slots across `{tot_att}` logged attempts). Lean 4.22 + Mathlib verified `{rec['n_theorems']}` theorems (`axioms = {rec['axioms_observed']}` ONLY). `SequenceMatcher` similarity cue gate: **`{gate['verdict']}`** (bidirectional `AUROC = {max(gate['auroc_edit_sim_all'], 1.0 - gate['auroc_edit_sim_all']):.4f}`, directional `AUROC = {gate['auroc_edit_sim_all']:.4f}`, LOTO `SequenceMatcher` `RPS = {gate['edit_sim_loto_rps']:.4f}`, constant `RPS = 0.2222`). *Protocol note: `gate71.py` implements `SequenceMatcher` similarity rather than exact Levenshtein or negation/conjunct-count AUROCs; Gemini `agy --print` text mode lacks structured tool-event telemetry.*",
        "- **Review status (post-run, 12-23-2026):** Arithmetic Results QA and cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`; bounded reporting fixes are applied and no second review was run. The earlier Plan QA requirement for evidence of genuinely lost coverage in `subtle_incomplete` is not closed. Two uninterpreted-function examples show why recorded flags are not automatically validated coverage losses: the `myfirstchar` omission is tautological over `String`/`List`, and the `security_102` retained conjuncts entail the omitted defence witness for arbitrary functions ([audit receipt](qa/label_redundancy_examples_12-23-2026.json)). Thus those two retained specifications are equivalent to gold under this limited review; this is not a bank relabeling. Experiment 76 later ran the 16-task bounded opaque-implementation redundancy audit (3/16 identified redundant, 13/16 retained unresolved); it did not prove semantic non-redundancy or close the essential-obligation and wrong-program coverage question, and no bank labels were changed.",
        f"- **H71a (`M2` beats constant & LOTO `SequenceMatcher` baseline on `>= 2/3` models):** **Numerical verdict: `{summary['verdicts']['h71a']}` on the recorded labels** (`{len(h71a_hits)}/3`: {', '.join(h71a_hits) if h71a_hits else 'none'}); Experiment 76's bounded N=13 sensitivity re-scoring does not confirm the coverage labels or the original edit-similarity comparison.",
        "",
        "## 1. Mode-Level Performance (`M1` Reference-Free vs `M2` With-Gold)",
        "",
        "| Model | Mode | Valid | RPS [95% CI] | ΔRPS vs Const (Holm p) | Clipped CE (1e-6) [95% CI] | 10-bin ECE | AUROC | Spearman ρ | Unsound Det | Incomplete Det | Rewrite FA |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        for mode in ("M1", "M2"):
            s = summary["models"][m][mode]
            md.append(
                f"| `{m}` | `{mode}` | {s['n_valid']}/{s['n_total']} | "
                f"{fmt_num(s['rps'][0])} [{fmt_num(s['rps'][1])}, {fmt_num(s['rps'][2])}] | "
                f"{fmt_signed(s['drps_vs_const'][0])} ({fmt_num(s['holm_vs_const'])}) | "
                f"{fmt_num(s['ce6'][0])} [{fmt_num(s['ce6'][1])}, {fmt_num(s['ce6'][2])}] | "
                f"{fmt_num(s['ece'])} | {fmt_num(s['auroc'])} | {fmt_num(s['spearman'])} | "
                f"{s['det_unsound_k']}/{s['det_unsound_n']} | {s['det_incomplete_k']}/{s['det_incomplete_n']} | {s['fa_rewrite_k']}/{s['fa_rewrite_n']} |"
            )
    md += [
        "",
        "## 2. H71a — Paired `M2` vs LOTO `SequenceMatcher` Edit-Similarity Baseline (Holm `m = 3`)",
        "",
        "| Model | Tasks | ΔRPS vs Edit-Sim [95% CI] | Exact p | Holm p |",
        "|---|---:|---:|---:|---:|",
    ]
    for r in h71a_edit_rows:
        md.append(
            f"| `{r['model']}` | {r['n_tasks']} | {fmt_signed(r['drps_vs_edit'][0])} [{fmt_signed(r['drps_vs_edit'][1])}, {fmt_signed(r['drps_vs_edit'][2])}] | "
            f"{fmt_num(r['p_vs_edit'])} | {fmt_num(r['holm_vs_edit'])} |"
        )
    md += [
        "",
        "## 3. H71b — Paired `M1` Detection Gap (`Unsound - Incomplete`, Holm `m = 3`)",
        "",
        "| Model | Tasks | ΔDet (`Unsound - Incomplete`) [95% CI] | Exact p | Holm p |",
        "|---|---:|---:|---:|---:|",
    ]
    for r in h71b_rows:
        md.append(
            f"| `{r['model']}` | {r['n_tasks']} | {fmt_signed(r['gap_uns_minus_inc'][0])} [{fmt_signed(r['gap_uns_minus_inc'][1])}, {fmt_signed(r['gap_uns_minus_inc'][2])}] | "
            f"{fmt_num(r['p_gap'])} | {fmt_num(r['holm_gap'])} |"
        )
    md += [
        "",
        "## 4. H71c — Paired Combined Gold-Reference + Equivalence-Instruction Contrast (`M2 - M1`, Holm `m = 3`)",
        "",
        "| Model | Tasks | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Holm p (CE) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        md.append(
            f"| `{r['model']}` | {r['n_complete_tasks']} | {fmt_signed(r['drps'][0])} [{fmt_signed(r['drps'][1])}, {fmt_signed(r['drps'][2])}] | "
            f"{fmt_num(r['p_rps'])} | {fmt_num(r['holm_rps'])} | "
            f"{fmt_signed(r['dce'][0])} [{fmt_signed(r['dce'][1])}, {fmt_signed(r['dce'][2])}] | {fmt_num(r['holm_ce'])} |"
        )
    (E71 / "results.md").write_text("\n".join(md) + "\n")
    print(f"WROTE summary71.json & results.md (H71a={summary['verdicts']['h71a']})")


if __name__ == "__main__":
    main()
