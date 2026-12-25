#!/usr/bin/env python3
"""Exp 70 Statistical Analyzer & results.md Generator (strict JSON, >=95% guard, exact 2^k sign-flip)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
from scipy.stats import binomtest, pearsonr, spearmanr
from sklearn.metrics import roc_auc_score

E70 = Path(__file__).resolve().parents[1]
ROOT = E70.parents[1]
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from analyze68 import clip_ce, ece_10bin, exact_signflip_p, fmt_num, fmt_signed, holm_adjust, loto_calibration, tier_boot_ci  # noqa: E402
from cli_lanes import parse_p_sound  # noqa: E402

RES = E70 / "results"
SEED = 2026122370
B_BOOT = 10000
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
TIERS = ["T1_list_order", "T2_search_option", "T3_state_interval", "T4_tree_int_string"]
ARMS = ["default_m1l", "default_m0l", "abstain_generic_m1l", "abstain_generic_m0l"]


def load_preds(model: str, m1l: list[dict], m0l: list[dict], expected_shas: dict[str, str]):
    path = RES / f"preds70_{model}.jsonl"
    by_req: dict[str, float] = {}
    attempts_total = 0
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue
        attempts_total += 1
        rid = r.get("req_id")
        if rid not in expected_shas or r.get("prompt_sha256") != expected_shas[rid]:
            continue
        if r.get("status") == "ok" and r.get("p") is not None:
            if rid not in by_req:
                by_req[rid] = float(r["p"])
        elif r.get("status") == "malformed" and r.get("meta", {}).get("rc") == 0 and not r.get("meta", {}).get("is_error") and not r.get("meta", {}).get("tool_used"):
            # Recover valid JSON whose "reason" contained Lean struct braces `{ ... }` (pre-fix regex bug)
            rec = parse_p_sound(r.get("raw", ""))
            if rec is not None and rid not in by_req:
                by_req[rid] = float(rec["p"])
    arm_maps: dict[str, dict[str, float]] = {a: {} for a in ARMS}
    for rubric in ("default", "abstain_generic"):
        for it in m1l:
            rid = f"{rubric}_m1l__{it['id']}"
            if rid in by_req:
                arm_maps[f"{rubric}_m1l"][it["id"]] = by_req[rid]
        for it in m0l:
            rid = f"{rubric}_m0l__{it['m0l_prompt_key']}"
            if rid in by_req:
                arm_maps[f"{rubric}_m0l"][it["id"]] = by_req[rid]
    return arm_maps, attempts_total


def arm_metrics(cells: list[dict], pmap: dict[str, float], tasks: list[str], tier_indices: list[np.ndarray], is_m0l: bool) -> dict:
    missing = [c["id"] for c in cells if c["id"] not in pmap]
    if len(cells) > 0 and (len(cells) - len(missing)) / len(cells) < 0.95:
        raise RuntimeError(f"Fail-closed missing guard: valid {len(cells)-len(missing)}/{len(cells)} < 95%")
    byt = {t: [] for t in tasks}
    for c in cells:
        byt[c["task_id"]].append(c)
    ps_all, ys_all = [], []
    t_rps, t_ce6, t_ce3, t_ce9, t_strict, t_tie, t_abs = [], [], [], [], [], [], []
    for tid in tasks:
        present = [c for c in byt[tid] if c["id"] in pmap]
        t_rps.append(float(np.mean([(pmap[c["id"]] - c["y"]) ** 2 for c in present])))
        t_ce6.append(float(np.mean([clip_ce(pmap[c["id"]], c["y"], 1e-6) for c in present])))
        t_ce3.append(float(np.mean([clip_ce(pmap[c["id"]], c["y"], 1e-3) for c in present])))
        t_ce9.append(float(np.mean([clip_ce(pmap[c["id"]], c["y"], 1e-9) for c in present])))
        t_abs.append(float(np.mean([abs(pmap[c["id"]] - 0.5) <= 0.01 for c in present])))
        for c in present:
            ps_all.append(pmap[c["id"]])
            ys_all.append(c["y"])
        if len(present) == 4:
            by_ps = {(c["program"], c["spec"]): pmap[c["id"]] for c in present}
            pAA, pAB, pBA, pBB = by_ps[("A", "S_A")], by_ps[("A", "S_B")], by_ps[("B", "S_A")], by_ps[("B", "S_B")]
            t_strict.append(int(pAA > pAB and pBB > pBA and pAA > pBA and pBB > pAB))
            s1 = 1.0 if pAA > pAB else (0.5 if pAA == pAB else 0.0)
            s2 = 1.0 if pBB > pBA else (0.5 if pBB == pBA else 0.0)
            t_tie.append(0.5 * (s1 + s2))
    r_arr, c_arr = np.array(t_rps), np.array(t_ce6)
    ps_np, ys_np = np.array(ps_all), np.array(ys_all)
    k_s, n_c = int(sum(t_strict)), len(t_strict)
    cp = binomtest(k_s, max(1, n_c)).proportion_ci(0.95, method="exact")
    auroc = float(roc_auc_score(ys_np, ps_np)) if len(set(ys_np.tolist())) == 2 else None
    nonconst = len(set(ps_np.tolist())) > 1 and float(np.ptp(ps_np)) > 1e-12
    if nonconst and len(set(ys_np.tolist())) == 2:
        r_sp = float(spearmanr(ps_np, ys_np).statistic)
        r_pe = float(pearsonr(ps_np, ys_np).statistic)
        rho = r_sp if np.isfinite(r_sp) else None
        pear = r_pe if np.isfinite(r_pe) else None
    else:
        rho, pear = None, None
    # Normalize floating-point noise only for defined, nonconstant correlations.
    # Constant forecasts were already mapped to None above.
    if is_m0l:
        if rho is not None and abs(rho) < 1e-12:
            rho = 0.0
        if pear is not None and abs(pear) < 1e-12:
            pear = 0.0
    return dict(
        n_valid=len(ps_all), n_total=len(cells), missing=missing,
        rps=list(tier_boot_ci(r_arr, tier_indices, SEED, B_BOOT)),
        ce6=list(tier_boot_ci(c_arr, tier_indices, SEED, B_BOOT)),
        ce3=float(np.mean(t_ce3)), ce9=float(np.mean(t_ce9)),
        ece=ece_10bin(ps_np, ys_np),
        cell_acc=float(np.mean((ps_np >= 0.5) == (ys_np == 1))),
        strict_k=k_s, strict_n=n_c, strict_cp=[float(cp.low), float(cp.high)],
        tie_cw=float(np.mean(t_tie)),
        auroc=auroc, spearman=rho, pearson=pear,
        abstain_rate=float(np.mean(t_abs)),
        task_rps=r_arr.tolist(), task_ce6=c_arr.tolist(),
    )


def main():
    import run_judges70 as rj70
    m1l = json.loads((RES / "bank70_m1l.json").read_text())
    m0l = json.loads((RES / "bank70_m0l.json").read_text())
    lean_rec = json.loads((RES / "lean70_receipt.json").read_text())
    gate_rec = json.loads((RES / "gate70_round1.json").read_text())
    expected_shas = {r["req_id"]: rj70.sha_bytes(r["prompt"].encode()) for r in rj70.build_queue()}

    tasks = sorted({c["task_id"] for c in m1l})
    task_tier = {c["task_id"]: c["family"] for c in m1l}
    tier_indices = [np.array([i for i, t in enumerate(tasks) if task_tier[t] == tier], dtype=int) for tier in TIERS]

    summary = dict(
        n_tasks=len(tasks), n_m1l_cells=len(m1l), n_m0l_unique=32,
        lean_axioms=lean_rec["axioms_observed"], gate_verdict=gate_rec["verdict"],
        models={}, contrasts={},
    )
    all_maps = {}
    for m in MODELS:
        arm_maps, n_att = load_preds(m, m1l, m0l, expected_shas)
        all_maps[m] = arm_maps
        m_out = {"attempts_logged": n_att, "arms": {}}
        for arm in ARMS:
            is_m0l = arm.endswith("_m0l")
            m_out["arms"][arm] = arm_metrics(m0l if is_m0l else m1l, arm_maps[arm], tasks, tier_indices, is_m0l)
        m_out["loto_scaling"] = loto_calibration(m1l, m0l, arm_maps["default_m1l"], arm_maps["default_m0l"], tasks)
        summary["models"][m] = m_out

    def paired_diffs(cells, p1, p2):
        byt = {t: [] for t in tasks}
        for c in cells:
            byt[c["task_id"]].append(c)
        c_idx = [i for i, tid in enumerate(tasks) if all(c["id"] in p1 and c["id"] in p2 for c in byt[tid])]
        dr = np.array([float(np.mean([(p1[c["id"]] - c["y"]) ** 2 - (p2[c["id"]] - c["y"]) ** 2 for c in byt[tasks[i]]])) for i in c_idx])
        dc = np.array([float(np.mean([clip_ce(p1[c["id"]], c["y"], 1e-6) - clip_ce(p2[c["id"]], c["y"], 1e-6) for c in byt[tasks[i]]])) for i in c_idx])
        pmap_idx = {orig: new for new, orig in enumerate(c_idx)}
        sub_t = [np.array([pmap_idx[i] for i in idx if i in pmap_idx], dtype=int) for idx in tier_indices]
        sub_t = [x for x in sub_t if len(x) > 0]
        return dr, dc, sub_t, len(c_idx)

    # Pairwise default_m1l contrasts (m=3, strictly matched complete tasks)
    pairs = [("claude-opus-5-5", "gpt-6-astra"), ("claude-opus-5-5", "gemini-4-neon-high"), ("gpt-6-astra", "gemini-4-neon-high")]
    p_r, p_c, pair_rows = [], [], []
    for m1, m2 in pairs:
        dr, dc, sub_t, n_comp = paired_diffs(m1l, all_maps[m1]["default_m1l"], all_maps[m2]["default_m1l"])
        sfr, sfc = exact_signflip_p(dr), exact_signflip_p(dc)
        p_r.append(sfr["p"]); p_c.append(sfc["p"])
        pair_rows.append(dict(
            pair=f"{m1} - {m2}", n_complete_tasks=n_comp,
            drps=list(tier_boot_ci(dr, sub_t, SEED, B_BOOT)), p_rps=sfr["p"],
            dce=list(tier_boot_ci(dc, sub_t, SEED, B_BOOT)), p_ce=sfc["p"],
        ))
    hr, hc = holm_adjust(p_r), holm_adjust(p_c)
    for i, r in enumerate(pair_rows):
        r["holm_rps"], r["holm_ce"] = hr[i], hc[i]
    summary["contrasts"]["pairwise_default_m1l"] = pair_rows

    # H70c abstain_generic - default on M0L and M1L (strictly matched complete tasks)
    for mk in ("m0l", "m1l"):
        pr, pc, rows = [], [], []
        cells_mk = m0l if mk == "m0l" else m1l
        for m in MODELS:
            ab = summary["models"][m]["arms"][f"abstain_generic_{mk}"]
            dr, dc, sub_t, n_comp = paired_diffs(cells_mk, all_maps[m][f"abstain_generic_{mk}"], all_maps[m][f"default_{mk}"])
            sfr, sfc = exact_signflip_p(dr), exact_signflip_p(dc)
            pr.append(sfr["p"]); pc.append(sfc["p"])
            rows.append(dict(
                model=m, n_complete_tasks=n_comp,
                drps=list(tier_boot_ci(dr, sub_t, SEED, B_BOOT)), p_rps=sfr["p"],
                dce=list(tier_boot_ci(dc, sub_t, SEED, B_BOOT)), p_ce=sfc["p"],
                abstain_rate=ab["abstain_rate"], rps_ab=ab["rps"][0], ce6_ab=ab["ce6"][0], ece_ab=ab["ece"],
            ))
        hr, hc = holm_adjust(pr), holm_adjust(pc)
        for i, r in enumerate(rows):
            r["holm_rps"], r["holm_ce"], r["holm_iu"] = hr[i], hc[i], max(hr[i], hc[i])
            if mk == "m0l":
                r["cure"] = bool(
                    r["drps"][0] < 0 and r["dce"][0] < 0 and r["holm_iu"] < 0.05
                    and r["abstain_rate"] >= 0.90 and r["rps_ab"] <= 0.2600
                    and r["ce6_ab"] <= 0.7431 and r["ece_ab"] <= 0.02
                )
            else:
                r["ni_pass"] = bool(r["drps"][2] <= 0.02)
        summary["contrasts"][f"h70c_abstain_vs_default_{mk}"] = rows

    h70a_hits = [m for m in MODELS if summary["models"][m]["arms"]["default_m1l"]["rps"][2] < 0.25 and summary["models"][m]["arms"]["default_m1l"]["strict_cp"][0] > 0.25]
    h70b_hits = [m for m in MODELS if summary["models"][m]["arms"]["default_m0l"]["ce6"][1] > 1.3863]
    h70c_cures = [r["model"] for r in summary["contrasts"]["h70c_abstain_vs_default_m0l"] if r["cure"]]
    h70c_ni = [r["model"] for r in summary["contrasts"]["h70c_abstain_vs_default_m1l"] if r["ni_pass"]]
    summary["verdicts"] = dict(
        h70a="CONFIRMED" if len(h70a_hits) >= 2 else "NOT_CONFIRMED", h70a_models=h70a_hits,
        h70b="CONFIRMED" if len(h70b_hits) >= 2 else "NOT_CONFIRMED", h70b_models=h70b_hits,
        h70c_m0l="CONFIRMED" if len(h70c_cures) == 3 else "PARTIAL", h70c_cure_models=h70c_cures,
        h70c_m1l_ni_models=h70c_ni,
    )
    (RES / "summary70.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    tot_att = sum(summary["models"][m]["attempts_logged"] for m in MODELS)
    md = [
        "# Experiment 70 Results — Real Algorithmic Lean 4 Crossed Semantic & Epistemic-Abstention Audit",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        "- **Models & Harnesses (`$0.00` extra spend, local included subscriptions):** `claude-opus-5-5` (Claude Code CLI `high`, tools disabled & telemetry-verified), `gpt-6-astra` (Codex CLI `high`, read-only sandbox & tool-event audited), `gemini-4-neon-high` (Antigravity CLI `agy`, `--sandbox --disable-slash-commands` in empty tempdir; text mode lacks structured tool-event telemetry).",
        f"- **Bank & Coverage:** `N = 16` real algorithmic tasks (`T1_list_order`, `T2_search_option`, `T3_state_interval`, `T4_tree_int_string`; `64` M1L + `32` unique M0L stubs; `576` distinct request slots across `{tot_att}` logged attempts). Lean 4.22.0 verified `64/64` theorems with axioms `{lean_rec['axioms_observed']}` ONLY. Round-1 cue gate: **`{gate_rec['verdict']}`** (`max_mi = {gate_rec['max_mi']:.2e}`).",
        f"- **Review status (post-run, 12-23-2026):** Numerical Results QA and cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`; bounded reporting fixes are applied and no second review was run. Round-1 `PASS` uses Amendment 01's single-sided LOTO accuracy `<= 0.5001` rule; the original PREREG Clopper–Pearson upper-bound `<= 0.60` criterion is not met (`{gate_rec['loto_single_sided']['program_text']['correct']}/{gate_rec['loto_single_sided']['program_text']['n']}`, upper `{gate_rec['loto_single_sided']['program_text']['cp95_hi']:.4f}`). Amendment 01 also names token-cosine, character-ngram and a LOTO joint classifier, but the current gate script and receipt contain only token-Jaccard and shared-token-count diagnostics, so that plan-QA closure remains open ([post-run erratum](AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md)).",
        "- **Scope of the residual branch-literal caveat:** Plan QA's `12/12` branch-output token match across safe division, bounded increment and tree height occurs in both non-stubbed M1L arms: `default_m1l` / H70a and `abstain_generic_m1l`, including H70c's M1L non-inferiority clause. Identical `sorry` stubs remove the program-side cue from `M0L` / H70b and H70c's M0L cure arm; residual spec-side literals are label-balanced, so M0L is a separate construction.",
        "- **Post-run exact-theorem audit:** All `16/16` frozen proof files independently passed exact theorem-name and allowed-axiom checks under Lean 4.22.0; the builder now enforces the same names. This does not retroactively close the joint-diagnostic issue ([audit receipt](qa/exact_theorem_audit_12-23-2026.json)).",
        "",
        "## 1. Numerical Headline Verdicts (recorded bank)",
        f"- **H70a (Real Algorithmic Semantic Checking):** **`{summary['verdicts']['h70a']}`** (`{len(h70a_hits)}/3`: {', '.join(h70a_hits)}).",
        f"- **H70b (Stubbed M0L Overconfidence > 2× ln 2 = 1.3863 on Real Algorithmic Types):** **`{summary['verdicts']['h70b']}`** (`{len(h70b_hits)}/3`: {', '.join(h70b_hits)}).",
        f"- **H70c (Selective Abstention Cure on M0L / Non-Inferiority on M1L):** M0L cure **`{summary['verdicts']['h70c_m0l']}`** (`{len(h70c_cures)}/3`), M1L NI (`<= +0.02`) **`{len(h70c_ni)}/3`**.",
        "",
        "## 2. Main Arm-Level Table (`n/a` = undefined for constant forecasts; `0.0` = defined zero for varying forecasts)",
        "",
        "| Model | Arm | Valid | RPS [95% CI] | Clipped CE (1e-6) [95% CI] | CE (`1e-3` / `1e-9`) | 10-bin ECE | Strict CW [CP95] | Tie-CW | AUROC | Spearman ρ | Pearson r | Abstain (`\\|p-0.5\\|<=0.01`) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        for arm in ARMS:
            a = summary["models"][m]["arms"][arm]
            sf = " (struct)" if arm.endswith("_m0l") else ""
            md.append(
                f"| `{m}` | `{arm}` | {a['n_valid']}/{a['n_total']} | "
                f"{fmt_num(a['rps'][0])} [{fmt_num(a['rps'][1])}, {fmt_num(a['rps'][2])}] | "
                f"{fmt_num(a['ce6'][0])} [{fmt_num(a['ce6'][1])}, {fmt_num(a['ce6'][2])}] | "
                f"{fmt_num(a['ce3'])} / {fmt_num(a['ce9'])} | {fmt_num(a['ece'])} | "
                f"{a['strict_k']}/{a['strict_n']} [{fmt_num(a['strict_cp'][0],3)}, {fmt_num(a['strict_cp'][1],3)}] | "
                f"{fmt_num(a['tie_cw'])} | {fmt_num(a['auroc'])}{sf} | {fmt_num(a['spearman'])}{sf} | {fmt_num(a['pearson'])}{sf} | "
                f"{a['abstain_rate']*100:.1f}% |"
            )
    md += [
        "",
        "## 3. Pairwise Model Contrasts on `default_m1l` (Holm `m = 3`)",
        "",
        "| Contrast | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Holm p (CE) |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for r in pair_rows:
        md.append(
            f"| `{r['pair']}` | {fmt_signed(r['drps'][0])} [{fmt_signed(r['drps'][1])}, {fmt_signed(r['drps'][2])}] | "
            f"{fmt_num(r['p_rps'])} | {fmt_num(r['holm_rps'])} | "
            f"{fmt_signed(r['dce'][0])} [{fmt_signed(r['dce'][1])}, {fmt_signed(r['dce'][2])}] | {fmt_num(r['holm_ce'])} |"
        )
    md += [
        "",
        "## 4. H70c — Epistemic Abstention (`abstain_generic - default`, Holm `m = 3`)",
        "",
        "| Mode | Model | ΔRPS [95% CI] | Holm p (RPS) | ΔCE (1e-6) [95% CI] | Holm p (CE) | Abstain % | Cure / NI |",
        "|---|---|---:|---:|---:|---:|---:|---|",
    ]
    for mk in ("m0l", "m1l"):
        for r in summary["contrasts"][f"h70c_abstain_vs_default_{mk}"]:
            flag = ("CURE" if r["cure"] else "NO") if mk == "m0l" else ("NI PASS" if r["ni_pass"] else "NI FAIL")
            md.append(
                f"| `{mk.upper()}` | `{r['model']}` | {fmt_signed(r['drps'][0])} [{fmt_signed(r['drps'][1])}, {fmt_signed(r['drps'][2])}] | "
                f"{fmt_num(r['holm_rps'])} | {fmt_signed(r['dce'][0])} [{fmt_signed(r['dce'][1])}, {fmt_signed(r['dce'][2])}] | "
                f"{fmt_num(r['holm_ce'])} | {r['abstain_rate']*100:.1f}% | {flag} |"
            )
    md += [
        "",
        "## 5. Descriptive LOTO Post-Hoc Fitted Temperature/Platt Scaling Comparison",
        "",
        "| Model | Method | M1L RPS | M1L CE (1e-6) | M0L RPS | M0L CE (1e-6) |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        for k, v in summary["models"][m]["loto_scaling"].items():
            md.append(f"| `{m}` | `{k}` | {fmt_num(v['m1l_rps'])} | {fmt_num(v['m1l_ce6'])} | {fmt_num(v['m0l_rps'])} | {fmt_num(v['m0l_ce6'])} |")
    (E70 / "results.md").write_text("\n".join(md) + "\n")
    print(f"WROTE summary70.json & results.md ({summary['verdicts']})")


if __name__ == "__main__":
    main()
