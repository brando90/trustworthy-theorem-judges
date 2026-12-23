#!/usr/bin/env python3
"""Exp 75 Analyzer: Combines Part A (nested-LOTO cue audit) + Part B (M1_equiv_instructed isolation)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
from scipy.stats import kendalltau, pearsonr, spearmanr
from sklearn.metrics import roc_auc_score

E75 = Path(__file__).resolve().parents[1]
ROOT = E75.parents[1]
RES = E75 / "results"
E71_RES = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"

sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/74_lean_tactic_witness_verifier_and_unconfounded_witness_ablation_start_23Dec2026/scripts"))
sys.path.insert(0, str(E75 / "scripts"))
from analyze68 import clip_ce, ece_10bin, exact_signflip_p, fmt_num, fmt_signed, holm_adjust  # noqa: E402
from analyze71 import boot_ci  # noqa: E402
from analyze74 import load_strict_map  # noqa: E402
from cue_and_weakening_audit75 import run_part_a  # noqa: E402
from run_judges71 import build_prompt as build_prompt71  # noqa: E402
from run_m1_equiv75 import build_queue, sha_bytes  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def _safe_corr(fn, a: list[float], b: list[float]) -> float | None:
    if len(set(a)) < 2 or len(set(b)) < 2:
        return None
    v = float(fn(a, b)[0])
    return v if np.isfinite(v) else None


def main():
    part_a = run_part_a()
    bank = json.loads((E71_RES / "bank71.json").read_text())
    reqs = build_queue()
    shas75 = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    shas71_m1 = {f"M1__{it['id']}": sha_bytes(build_prompt71("M1", it).encode()) for it in bank}
    shas71_m2 = {f"M2__{it['id']}": sha_bytes(build_prompt71("M2", it).encode()) for it in bank}

    tasks = sorted({c["task_id"] for c in bank})
    byt = {t: [c for c in bank if c["task_id"] == t] for t in tasks}

    m1_maps = {m: load_strict_map(E71_RES / f"preds71_{m}.jsonl", m, "item_id", shas71_m1, mode_filter="M1") for m in MODELS}
    m2_maps = {m: load_strict_map(E71_RES / f"preds71_{m}.jsonl", m, "item_id", shas71_m2, mode_filter="M2") for m in MODELS}
    for m in MODELS:
        assert len(m1_maps[m]) == 48 and len(m2_maps[m]) == 48, f"Upstream Exp 71 incomplete for {m}"

    part_b = {}
    p_inst_r, p_inst_c, p_gold_r, p_gold_c = [], [], [], []
    for m in MODELS:
        p75 = load_strict_map(RES / f"preds75_{m}.jsonl", m, "item_id", shas75)
        att = sum(1 for l in (RES / f"preds75_{m}.jsonl").read_text().splitlines() if l.strip())
        assert len(p75) >= 46, f"Part B completeness <95% for {m}: {len(p75)}/48"

        tr75, tc75, d_inst_r, d_inst_c, d_gold_r, d_gold_c = [], [], [], [], [], []
        fa_rw, det_u, det_i = 0, 0, 0
        ys_all, ps_all = [], []
        for t in tasks:
            items = byt[t]
            if not all(c["id"] in p75 for c in items):
                continue
            r75 = float(np.mean([(p75[c["id"]] - c["y"]) ** 2 for c in items]))
            c75 = float(np.mean([clip_ce(p75[c["id"]], c["y"], 1e-6) for c in items]))
            r1 = float(np.mean([(m1_maps[m][c["id"]] - c["y"]) ** 2 for c in items]))
            c1 = float(np.mean([clip_ce(m1_maps[m][c["id"]], c["y"], 1e-6) for c in items]))
            r2 = float(np.mean([(m2_maps[m][c["id"]] - c["y"]) ** 2 for c in items]))
            c2 = float(np.mean([clip_ce(m2_maps[m][c["id"]], c["y"], 1e-6) for c in items]))
            tr75.append(r75); tc75.append(c75)
            d_inst_r.append(r75 - r1); d_inst_c.append(c75 - c1)
            d_gold_r.append(r2 - r75); d_gold_c.append(c2 - c75)
            for c in items:
                p = p75[c["id"]]
                ys_all.append(c["y"]); ps_all.append(p)
                if c["variant"] == "gold_equiv_rewrite" and p < 0.5:
                    fa_rw += 1
                elif c["variant"] == "subtle_unsound" and p < 0.5:
                    det_u += 1
                elif c["variant"] == "subtle_incomplete" and p < 0.5:
                    det_i += 1

        sf_ir, sf_ic = exact_signflip_p(np.array(d_inst_r)), exact_signflip_p(np.array(d_inst_c))
        sf_gr, sf_gc = exact_signflip_p(np.array(d_gold_r)), exact_signflip_p(np.array(d_gold_c))
        p_inst_r.append(sf_ir["p"]); p_inst_c.append(sf_ic["p"])
        p_gold_r.append(sf_gr["p"]); p_gold_c.append(sf_gc["p"])

        part_b[m] = dict(
            attempts_logged=att, n_valid=len(p75), n_complete_tasks=len(tr75),
            m1_equiv_rps=boot_ci(np.array(tr75)),
            m1_equiv_ce6=boot_ci(np.array(tc75)),
            m1_equiv_ece=float(ece_10bin(np.array(ps_all), np.array(ys_all))),
            m1_equiv_auroc=float(roc_auc_score(ys_all, ps_all)),
            m1_equiv_spearman=_safe_corr(spearmanr, ps_all, ys_all),
            m1_equiv_pearson=_safe_corr(pearsonr, ps_all, ys_all),
            m1_equiv_kendall=_safe_corr(kendalltau, ps_all, ys_all),
            fa_rewrite=fa_rw, det_unsound=det_u, det_incomplete=det_i,
            inst_effect_rps=boot_ci(np.array(d_inst_r)), p_inst_rps=sf_ir["p"], k_nonzero_inst_rps=sf_ir["k_nonzero"],
            inst_effect_ce6=boot_ci(np.array(d_inst_c)), p_inst_ce6=sf_ic["p"], k_nonzero_inst_ce6=sf_ic["k_nonzero"],
            pure_gold_rps=boot_ci(np.array(d_gold_r)), p_gold_rps=sf_gr["p"], k_nonzero_gold_rps=sf_gr["k_nonzero"],
            pure_gold_ce6=boot_ci(np.array(d_gold_c)), p_gold_ce6=sf_gc["p"], k_nonzero_gold_ce6=sf_gc["k_nonzero"],
        )

    h_ir, h_ic = holm_adjust(p_inst_r), holm_adjust(p_inst_c)
    h_gr, h_gc = holm_adjust(p_gold_r), holm_adjust(p_gold_c)
    h_joint6_r = holm_adjust(p_inst_r + p_gold_r)
    for i, m in enumerate(MODELS):
        part_b[m]["holm_inst_rps"] = h_ir[i]
        part_b[m]["holm_inst_ce6"] = h_ic[i]
        part_b[m]["holm_gold_rps"] = h_gr[i]
        part_b[m]["holm_gold_ce6"] = h_gc[i]
        part_b[m]["holm_m6_inst_rps"] = h_joint6_r[i]
        part_b[m]["holm_m6_gold_rps"] = h_joint6_r[3 + i]

    h75a_sim_hits = [r["model"] for r in part_a["m2_vs_nested_sim"] if r["drps"][0] < 0 and r["holm_p"] < 0.05]
    h75a_full_hits = [r["model"] for r in part_a["m2_vs_nested_full"] if r["drps"][0] < 0 and r["holm_p"] < 0.05]
    h75b_hits = [m for m in MODELS if part_b[m]["pure_gold_rps"][0] < 0 and part_b[m]["holm_gold_rps"] < 0.05]
    summary = dict(
        bank71_sha256=part_a["bank71_sha256"],
        h75a_sim_verdict="CONFIRMED" if len(h75a_sim_hits) >= 2 else "NOT_CONFIRMED",
        h75a_sim_models=h75a_sim_hits,
        h75a_full_verdict="CONFIRMED" if len(h75a_full_hits) >= 2 else "NOT_CONFIRMED",
        h75a_full_models=h75a_full_hits,
        h75b_verdict="CONFIRMED" if len(h75b_hits) >= 2 else "NOT_CONFIRMED",
        h75b_models=h75b_hits,
        part_a=part_a,
        part_b=part_b,
    )
    (RES / "summary75.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    md = [
        "# Experiment 75 Results — Complete Lexical Cue Audit & Gold-Reference Isolation (`M1_equiv_instructed`)",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        "- **Spend & Harnesses:** `$0.00` extra spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`; note that Gemini `agy --print` text mode lacks structured tool-event telemetry). `M1_equiv_instructed` matches Exp 71 `M1` plus the exact `M2` equivalence clause; frozen Exp 71 `M2` retains minor `/Post` and `CANDIDATE` wording differences.",
        f"- **H75a (Nested-LOTO String-Similarity Baseline `RPS = {part_a['cue_loto_summary']['nested_loto_string_sim']['rps']:.4f}`):** **`{summary['h75a_sim_verdict']}`** (`{len(h75a_sim_hits)}/3`: {', '.join(h75a_sim_hits) if h75a_sim_hits else 'none'}).",
        f"- **H75a (Nested-LOTO Full Lexical/Operator-Delta Baseline `RPS = {part_a['cue_loto_summary']['nested_loto_full_lexical']['rps']:.4f}`, `AUROC = {part_a['cue_loto_summary']['nested_loto_full_lexical']['auroc']:.4f}`):** **`{summary['h75a_full_verdict']}`** (`{len(h75a_full_hits)}/3` — operator-delta `neg_count_delta`/`conj_count_delta` diff features separate Exp 71's single-site edits when gold is supplied; even gold-free `loto_gold_free_2feat` reaches `RPS = 0.1528`, `AUROC = 0.8457` via `neg_count_cand == 1` on `16/16` unsound items).",
        f"- **H75b (Gold-Reference Contrast with Equivalence Instruction Matched, `M2 - M1_equiv_instructed < 0` on `>= 2/3`):** **`{summary['h75b_verdict']}`** (`{len(h75b_hits)}/3`: {', '.join(h75b_hits) if h75b_hits else 'none'}).",
        f"- **Syntactic Incomplete-Obligation Audit:** `{part_a['incomplete_obligation_audit']['n_strictly_fewer_conjuncts']}/16` strictly fewer conjuncts, `{part_a['incomplete_obligation_audit']['n_zero_predicate_duplication']}/16` zero dropped-predicate duplication in surviving conjuncts (syntactic non-duplication only; Exp 71's `qa/label_redundancy_examples_12-23-2026.json` already proved in Lean 4.22 that at least `2/16` omissions are semantically redundant).",
        "",
        "## 1. Part A — Full Lexical Cue Suite on Exp 71 (`48` VB256 specs)",
        "",
        "| Feature | Directional AUROC | Bidirectional AUROC |",
        "|---|---:|---:|",
    ]
    for fn, fv in part_a["single_cues"].items():
        md.append(f"| `{fn}` | {fv['directional_auroc']:.4f} | {fv['bidirectional_auroc']:.4f} |")
    md += [
        "",
        "| LOTO Cue Baseline | LOTO RPS | LOTO AUROC |",
        "|---|---:|---:|",
    ]
    for bn, bv in part_a["cue_loto_summary"].items():
        md.append(f"| `{bn}` | {bv['rps']:.4f} | {bv['auroc']:.4f} |")
    md += [
        "",
        "## 2. Part B — Decomposing Exp 71 `H71c` (`M2 - M1`) via `M1_equiv_instructed` (`48` items / `16` tasks)",
        "",
        "| Model | Valid | `M1_equiv` RPS [95% CI] | `M1_equiv` CE (`1e-6`) | ECE | AUROC | ρ / r / τ | Rewrite FA / Unsound / Incomp | Instruction Effect (`M1_equiv - M1`) ΔRPS [95% CI] (Holm `m=3` / `m=6`) | Pure Gold Value (`M2 - M1_equiv`) ΔRPS [95% CI] (Holm `m=3` / `m=6`) | Pure Gold ΔCE (Holm `m=3`) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        b = part_b[m]
        corrs = f"{fmt_num(b['m1_equiv_spearman'],3)}/{fmt_num(b['m1_equiv_pearson'],3)}/{fmt_num(b['m1_equiv_kendall'],3)}"
        md.append(
            f"| `{m}` | {b['n_valid']}/48 | {fmt_num(b['m1_equiv_rps'][0])} [{fmt_num(b['m1_equiv_rps'][1])}, {fmt_num(b['m1_equiv_rps'][2])}] | "
            f"{fmt_num(b['m1_equiv_ce6'][0])} | {fmt_num(b['m1_equiv_ece'])} | {fmt_num(b['m1_equiv_auroc'])} | {corrs} | "
            f"{b['fa_rewrite']}/16 / {b['det_unsound']}/16 / {b['det_incomplete']}/16 | "
            f"{fmt_signed(b['inst_effect_rps'][0])} [{fmt_signed(b['inst_effect_rps'][1])}, {fmt_signed(b['inst_effect_rps'][2])}] ({fmt_num(b['holm_inst_rps'])} / {fmt_num(b['holm_m6_inst_rps'])}) | "
            f"{fmt_signed(b['pure_gold_rps'][0])} [{fmt_signed(b['pure_gold_rps'][1])}, {fmt_signed(b['pure_gold_rps'][2])}] ({fmt_num(b['holm_gold_rps'])} / {fmt_num(b['holm_m6_gold_rps'])}) | "
            f"{fmt_signed(b['pure_gold_ce6'][0])} ({fmt_num(b['holm_gold_ce6'])}) |"
        )
    (E75 / "results.md").write_text("\n".join(md) + "\n")
    print(f"WROTE summary75.json & results.md (H75a_sim={summary['h75a_sim_verdict']}, H75a_full={summary['h75a_full_verdict']}, H75b={summary['h75b_verdict']})")


if __name__ == "__main__":
    main()
