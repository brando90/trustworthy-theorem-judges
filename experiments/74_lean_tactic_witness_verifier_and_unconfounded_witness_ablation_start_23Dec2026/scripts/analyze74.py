#!/usr/bin/env python3
"""Exp 74 Analyzer: Combines Part A (tactic-assisted replayable Lean receipts) + Part B (unconfounded ablation)."""
from __future__ import annotations

import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.stats import binomtest

E74 = Path(__file__).resolve().parents[1]
ROOT = E74.parents[1]
RES = E74 / "results"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/scripts"))
sys.path.insert(0, str(E74 / "scripts"))
from analyze68 import clip_ce, exact_signflip_p, fmt_num, fmt_signed, holm_adjust  # noqa: E402
from analyze71 import boot_ci  # noqa: E402
from run_blind_soundness74 import build_queue, sha_bytes  # noqa: E402
from run_judges71 import build_prompt as build_prompt71  # noqa: E402
from run_witness73 import build_queue as build_queue73  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def load_strict_map(path: Path, model: str, id_field: str, expected_shas: dict[str, str], req_id_field: str = "req_id", mode_filter: str | None = None) -> dict[str, float]:
    out = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if mode_filter and r.get("mode") != mode_filter:
            continue
        rid = r.get(req_id_field)
        cid = r.get(id_field)
        if (
            r.get("status") == "ok"
            and r.get("model") == model
            and rid in expected_shas
            and r.get("prompt_sha256") == expected_shas[rid]
            and cid
            and cid not in out
        ):
            out[cid] = float(r["p"])
    return out


def main():
    b70_path = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results/bank70_m1l.json"
    b71_path = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/bank71.json"
    b70_sha = hashlib.sha256(b70_path.read_bytes()).hexdigest()
    b71_sha = hashlib.sha256(b71_path.read_bytes()).hexdigest()

    receipts = [json.loads(l) for l in (RES / "witness_receipts74.jsonl").read_text().splitlines() if l.strip()]
    assert len(receipts) == 192, f"Expected 192 Part A receipts, got {len(receipts)}"

    part_a = {}
    for m in MODELS:
        m_recs = [r for r in receipts if r["model"] == m]
        by_src = {}
        for src in ("exp70", "exp71"):
            sub = [r for r in m_recs if r["source_exp"] == src]
            pos = [r for r in sub if r["y"] == 1]
            neg = [r for r in sub if r["y"] == 0]
            assert len(pos) == 16 and len(neg) == 16
            fa = sum(1 for r in pos if r["verified"])
            rec = sum(1 for r in neg if r["verified"])
            cats_neg = dict(sorted(Counter(r["category"] for r in neg).items()))
            cp = binomtest(fa, len(pos)).proportion_ci(0.95, method="exact")
            by_src[src] = dict(
                n_total=len(sub), n_sound=len(pos), n_unsound=len(neg),
                cert_fa=fa, cert_fa_cp95=[float(cp.low), float(cp.high)],
                cert_recall=rec, neg_categories=cats_neg,
            )
        all_pos = [r for r in m_recs if r["y"] == 1]
        assert len(all_pos) == 32
        pooled_fa = sum(1 for r in all_pos if r["verified"])
        cp_pool = binomtest(pooled_fa, len(all_pos)).proportion_ci(0.95, method="exact")
        part_a[m] = dict(
            pooled_cert_fa=pooled_fa, pooled_n_sound=len(all_pos),
            pooled_fa_cp95=[float(cp_pool.low), float(cp_pool.high)],
            by_source=by_src,
        )

    # Part B: Unconfounded soundness-only ablation on 32 Exp 71 items
    reqs = build_queue()
    shas74 = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    shas73 = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in build_queue73()}
    b71 = json.loads(b71_path.read_text())
    shas71_m1 = {f"M1__{it['id']}": sha_bytes(build_prompt71("M1", it).encode()) for it in b71}

    tasks = sorted({r["task_id"] for r in reqs})
    byt = {t: [r for r in reqs if r["task_id"] == t] for t in tasks}

    e73_res = ROOT / "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/results"
    e71_res = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"
    exp73_maps = {m: load_strict_map(e73_res / f"preds73_{m}.jsonl", m, "source_id", shas73) for m in MODELS}
    exp71_m1_maps = {m: load_strict_map(e71_res / f"preds71_{m}.jsonl", m, "item_id", shas71_m1, mode_filter="M1") for m in MODELS}

    part_b = {}
    p_wit_rps, p_wit_ce, p_crit_rps, p_crit_ce = [], [], [], []
    for m in MODELS:
        p74 = load_strict_map(RES / f"preds74_{m}.jsonl", m, "source_id", shas74)
        att = sum(1 for l in (RES / f"preds74_{m}.jsonl").read_text().splitlines() if l.strip())
        assert len(p74) >= 31, f"Part B completeness <95% for {m}: {len(p74)}/32"

        tr74, tc74, d_wit_r, d_wit_c, d_crit_r, d_crit_c = [], [], [], [], [], []
        fa74, n_pos74, det74, n_neg74 = 0, 0, 0, 0
        for t in tasks:
            items = byt[t]
            if not all(it["source_id"] in p74 for it in items):
                continue
            r74 = float(np.mean([(p74[it["source_id"]] - it["y"]) ** 2 for it in items]))
            c74 = float(np.mean([clip_ce(p74[it["source_id"]], it["y"], 1e-6) for it in items]))
            tr74.append(r74); tc74.append(c74)
            for it in items:
                if it["y"] == 1:
                    n_pos74 += 1
                    if p74[it["source_id"]] < 0.5:
                        fa74 += 1
                else:
                    n_neg74 += 1
                    if p74[it["source_id"]] < 0.5:
                        det74 += 1
            if all(it["source_id"] in exp73_maps[m] for it in items):
                r73 = float(np.mean([(exp73_maps[m][it["source_id"]] - it["y"]) ** 2 for it in items]))
                c73 = float(np.mean([clip_ce(exp73_maps[m][it["source_id"]], it["y"], 1e-6) for it in items]))
                d_wit_r.append(r73 - r74)
                d_wit_c.append(c73 - c74)
            if all(it["source_id"] in exp71_m1_maps[m] for it in items):
                r71 = float(np.mean([(exp71_m1_maps[m][it["source_id"]] - it["y"]) ** 2 for it in items]))
                c71 = float(np.mean([clip_ce(exp71_m1_maps[m][it["source_id"]], it["y"], 1e-6) for it in items]))
                d_crit_r.append(r74 - r71)
                d_crit_c.append(c74 - c71)

        sf_wr, sf_wc = exact_signflip_p(np.array(d_wit_r)), exact_signflip_p(np.array(d_wit_c))
        sf_cr, sf_cc = exact_signflip_p(np.array(d_crit_r)), exact_signflip_p(np.array(d_crit_c))
        p_wit_rps.append(sf_wr["p"]); p_wit_ce.append(sf_wc["p"])
        p_crit_rps.append(sf_cr["p"]); p_crit_ce.append(sf_cc["p"])

        part_b[m] = dict(
            attempts_logged=att, n_valid=len(p74), n_complete_tasks=len(tr74),
            blind_soundness_rps=boot_ci(np.array(tr74)),
            blind_soundness_ce6=boot_ci(np.array(tc74)),
            blind_soundness_fa=fa74, n_sound=n_pos74, blind_soundness_det=det74, n_unsound=n_neg74,
            witness_minus_blind_rps=boot_ci(np.array(d_wit_r)), p_wit_rps=sf_wr["p"], k_nonzero_wit_rps=sf_wr["k_nonzero"],
            witness_minus_blind_ce6=boot_ci(np.array(d_wit_c)), p_wit_ce6=sf_wc["p"], k_nonzero_wit_ce6=sf_wc["k_nonzero"],
            blind_soundness_minus_m1_rps=boot_ci(np.array(d_crit_r)), p_crit_rps=sf_cr["p"], k_nonzero_crit_rps=sf_cr["k_nonzero"],
            blind_soundness_minus_m1_ce6=boot_ci(np.array(d_crit_c)), p_crit_ce6=sf_cc["p"], k_nonzero_crit_ce6=sf_cc["k_nonzero"],
        )

    h_wr, h_wc = holm_adjust(p_wit_rps), holm_adjust(p_wit_ce)
    h_cr, h_cc = holm_adjust(p_crit_rps), holm_adjust(p_crit_ce)
    for i, m in enumerate(MODELS):
        part_b[m]["holm_wit_rps"] = h_wr[i]
        part_b[m]["holm_wit_ce6"] = h_wc[i]
        part_b[m]["holm_crit_rps"] = h_cr[i]
        part_b[m]["holm_crit_ce6"] = h_cc[i]

    e73_rec = {"claude-opus-5-5": 2, "gpt-6-astra": 1, "gemini-4-neon-high": 1}
    h74a_fa_ok = all(part_a[m]["pooled_cert_fa"] == 0 for m in MODELS)
    h74a_improved = [m for m in MODELS if part_a[m]["by_source"]["exp71"]["cert_recall"] > e73_rec[m]]
    h74a_verdict = "CONFIRMED" if (h74a_fa_ok and len(h74a_improved) >= 2) else "NOT_CONFIRMED"
    h74b_hits = [m for m in MODELS if part_b[m]["holm_wit_rps"] < 0.05]
    h74b_verdict = "EFFECT_DETECTED" if len(h74b_hits) >= 2 else "NO_EFFECT_ESTABLISHED"

    summary = dict(
        lean_version=receipts[0]["lean_version"],
        bank70_sha256=b70_sha,
        bank71_sha256=b71_sha,
        h74a_verdict=h74a_verdict,
        h74a_improved_models=h74a_improved,
        h74b_verdict=h74b_verdict,
        h74b_sig_models=h74b_hits,
        part_a=part_a,
        part_b=part_b,
    )
    (RES / "summary74.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    md = [
        "# Experiment 74 Results — Tactic-Assisted Lean 4.22 + Mathlib Witness Re-Verification & Unconfounded Soundness-Only Witness Ablation",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        f"- **Lean Version:** `{summary['lean_version']}` | **Spend & Harnesses:** `$0.00` extra spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`). All `192/192` per-item verification receipts persisted in `results/witness_receipts74.jsonl`. Task-cluster bootstrap uses `B = 10,000` resamples (`seed = 2026122371`).",
        f"- **H74a (Zero Certified FA `0/32` on `3/3` & Improved Mathlib VB256 Witness Recall vs historical `df211d7a` Exp 73 baseline on `>= 2/3`):** **`{h74a_verdict}`** (`improved: {len(h74a_improved)}/3`: {', '.join(h74a_improved) if h74a_improved else 'none'}). *Baseline provenance note: the historical commit-`df211d7a` Exp 73 counts (`15/16, 11/16, 14/16` and `2/16, 1/16, 1/16`) were subsequently withdrawn by Exp 73's post-run erratum (`AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md`); Exp 74's replayable `192/192` receipts stand as the primary certified record.*",
        f"- **H74b (Unconfounded Witness-Requesting Effect `Exp 73 - Exp 74` on primary RPS, two-sided Holm `m = 3`, `alpha = 0.05` on `>= 2/3`):** **`{h74b_verdict}`** (`sig: {len(h74b_hits)}/3`: {', '.join(h74b_hits) if h74b_hits else 'none'}).",
        "",
        "## 1. Part A — Tactic-Assisted Lean 4.22 (+ Mathlib) Witness Verification & Failure Taxonomy (`192/192` Replayable Receipts)",
        "- **Timeout & byte-identical witness note:** Per-invocation wall-clock limits are `30s` (`exp70`) and `60s` (`exp71`, `max_workers=2`); timeouts remain unresolved (not disproof failures). All three frontier models emitted `16/16` byte-identical `exp71` unsound `witness_lean` strings—every one verified in `2.96s–12.88s` on `claude-opus-5-5`—so `gpt-6-astra` (`timeout=6`) and `gemini-4-neon-high` (`timeout=15`) reflect non-deduplicated `60s` Mathlib compilation contention under concurrent CPU load rather than witness invalidity.",
        "",
        "| Source | Model | Certified FA (`y=1`) [CP95] | Hist. Exp 73 (`df211d7a`) | Exp 74 Tactic-Assisted Recall (`y=0`) | Unsound Failure Breakdown |",
        "|---|---|---:|---:|---:|---|",
    ]
    e73_map_rec = {
        ("exp70", "claude-opus-5-5"): 15, ("exp70", "gpt-6-astra"): 11, ("exp70", "gemini-4-neon-high"): 14,
        ("exp71", "claude-opus-5-5"): 2, ("exp71", "gpt-6-astra"): 1, ("exp71", "gemini-4-neon-high"): 1,
    }
    for src in ("exp70", "exp71"):
        for m in MODELS:
            st = part_a[m]["by_source"][src]
            cats = ", ".join(f"{k}={v}" for k, v in st["neg_categories"].items())
            md.append(
                f"| `{src}` | `{m}` | {st['cert_fa']}/{st['n_sound']} [{st['cert_fa_cp95'][0]:.3f}, {st['cert_fa_cp95'][1]:.3f}] | "
                f"{e73_map_rec[(src, m)]}/16 | **{st['cert_recall']}/{st['n_unsound']}** | `{cats}` |"
            )
    md += [
        "",
        "- **Pooled Certified FA (`y=1`, Exp 70 + Exp 71):** " + ", ".join(
            f"`{m}` {part_a[m]['pooled_cert_fa']}/{part_a[m]['pooled_n_sound']} [{part_a[m]['pooled_fa_cp95'][0]:.3f}, {part_a[m]['pooled_fa_cp95'][1]:.3f}]"
            for m in MODELS
        ) + ".",
        "",
        "## 2. Part B — Unconfounded Decomposition on 32-Item Sound/Unsound VB256 Subset (`16` Tasks)",
        "",
        "| Model | Valid | Blind Soundness RPS [95% CI] | Blind FA / Det | Pure Witness Effect (`Exp73 - Exp74`) ΔRPS [95% CI] (Holm p) | Pure Witness ΔCE [95% CI] (Holm p) | Criterion (+ minor M1 wording/verdict-key) Effect (`Exp74 - Exp71 M1_32`) ΔRPS [95% CI] (Holm p) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        b = part_b[m]
        md.append(
            f"| `{m}` | {b['n_valid']}/32 | {fmt_num(b['blind_soundness_rps'][0])} [{fmt_num(b['blind_soundness_rps'][1])}, {fmt_num(b['blind_soundness_rps'][2])}] | "
            f"{b['blind_soundness_fa']}/{b['n_sound']} / {b['blind_soundness_det']}/{b['n_unsound']} | "
            f"{fmt_signed(b['witness_minus_blind_rps'][0])} [{fmt_signed(b['witness_minus_blind_rps'][1])}, {fmt_signed(b['witness_minus_blind_rps'][2])}] ({fmt_num(b['holm_wit_rps'])}) | "
            f"{fmt_signed(b['witness_minus_blind_ce6'][0])} [{fmt_signed(b['witness_minus_blind_ce6'][1])}, {fmt_signed(b['witness_minus_blind_ce6'][2])}] ({fmt_num(b['holm_wit_ce6'])}) | "
            f"{fmt_signed(b['blind_soundness_minus_m1_rps'][0])} [{fmt_signed(b['blind_soundness_minus_m1_rps'][1])}, {fmt_signed(b['blind_soundness_minus_m1_rps'][2])}] ({fmt_num(b['holm_crit_rps'])}) |"
        )
    (E74 / "results.md").write_text("\n".join(md) + "\n")
    print(f"WROTE summary74.json & results.md (H74a={h74a_verdict}, H74b={h74b_verdict})")


if __name__ == "__main__":
    main()
