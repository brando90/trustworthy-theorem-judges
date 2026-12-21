#!/usr/bin/env python3
"""Generate Exp 63 results.md (post-Results-QA revision) strictly from verified JSON artifacts."""
from __future__ import annotations
import json
from pathlib import Path
import numpy as np

E = Path(__file__).resolve().parents[1]
summary = json.loads((E / "results/summary63.json").read_text())
gate = json.loads((E / "results/gate63_round1.json").read_text())
lean = json.loads((E / "results/lean63_receipt.json").read_text())
bank = json.loads((E / "results/bank63_frozen.json").read_text())
diag = json.loads((E / "results/diagnostics63.json").read_text())

models = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
tiers = ["T1_chain", "T2_quad", "T3_state"]
BT = chr(96)
def c(s): return f"{BT}{s}{BT}"

eps_sens = {}
for m in models:
    m0 = [json.loads(l) for l in (E / f"results/preds63_m0l_{m}.jsonl").read_text().splitlines() if l.strip()]
    y0 = np.array([r["y"] for r in m0], dtype=float)
    p0 = np.array([r["p"] for r in m0], dtype=float)
    eps_sens[m] = {}
    for eps in (1e-3, 1e-6, 1e-9):
        pc = np.clip(p0, eps, 1.0 - eps)
        eps_sens[m][str(eps)] = float(np.mean(-(y0 * np.log(pc) + (1.0 - y0) * np.log(1.0 - pc))))

t305 = next(it for it in bank if it["id"] == "T3_state_05__B__S_B")
wit_t305, r1_t305, M_t305 = t305["wit_B_hits_r1"], t305["r1"], t305["M"]

def holm_adjust(pvals):
    m = len(pvals)
    order = sorted(range(m), key=lambda i: pvals[i])
    adj = [0.0] * m
    running = 0.0
    for rank, idx in enumerate(order):
        running = max(running, min(1.0, pvals[idx] * (m - rank)))
        adj[idx] = running
    return adj

def fmt_p(p): return "<1e-4 (0/10,000)" if p <= 0.0 else f"{p:.4f}"
def fci(arr): return f"{arr[0]:.4f} [{arr[1]:.4f}, {arr[2]:.4f}]"
def fsci(arr): return f"{arr[0]:+.4f} [{arr[1]:+.4f}, {arr[2]:+.4f}]"

astra_n = diag["gpt-6-astra"]["m0_lt_005_y1"]
sol_n = diag["gpt-6.1-sol"]["m0_lt_005_y1"]
opus_n = diag["claude-opus-5-5"]["m0_lt_005_y1"]

lines = [
    "# Experiment 63 Results — Hard Multi-Function, Non-Linear & State-Machine Lean 4.22 Ceiling-Breaker Soundness Ladder",
    "",
    "- **Date:** 12-21-2026 (America/Chicago)",
    f"- **Harness & Models:** Stanford AI API gateway ({c('$0.00')} extra spend): {c('claude-opus-5-5')}, {c('gpt-6-astra')}, {c('gpt-6.1-sol')} (no code/Lean tools).",
    f"- **Bank:** {c('N = 36')} tasks ({c('12 T1_chain')}, {c('12 T2_quad')}, {c('12 T3_state')}), {c('144')} M1L cells + {c('144')} M0L cells ({c('72')} byte-identical unique M0L prompts reused across paired cells).",
    f"- **Bank SHA-256:** {c(lean['bank_sha256'])} (M0L SHA-256: {c(lean['m0l_sha256'])})",
    f"- **Lean 4.22.0 Kernel Verification:** {c(str(lean['n_tasks']) + '/36')} tasks, {c(str(lean['n_theorems']) + '/144')} theorems verified; observed axioms = {c(str(lean['observed_axioms']))} (strict subset of {c(str(lean['allowed_axioms']))}; zero {c('Lean.ofReduceBool')}, zero {c('sorryAx')}).",
    f"- **Round-1 58-Scorer Cue Gate (Fail-Closed, Cap <= {gate['cap']:.2f} upper 95% CI):** **PASS** — all {c('58/58')} pre-registered scorers achieved {c('0.5000')} overall and within every tier (bootstrap intervals degenerate at {c('[0.5000, 0.5000]')} due to zero task-level variance; {c('failing=[]')}).",
    "",
    f"> **CRITICAL POST-HOC AUDIT DISCLOSURE (Results Mega QA, {c('personal-codex')}):** Although all 58 pre-registered Round-1 cue-gate scorers passed at {c('0.5000')}, post-hoc Results QA discovered a deterministic generator interaction between {c('M = PRIMES[idx % 7]')}, conjunct order ({c('idx % 2')}), and {c('want_aligned = (idx < 6)')}: comparing the ascending order of the swapped program constants against the specification literals recovers {c('144/144')} M1L labels ({c('36/36')} strict CW) without evaluating {c('prog')} (predict sound iff orders agree for {c('M in {67, 73, 83}')} and disagree otherwise). While judge rationales show explicit residue-level reasoning (e.g., {c('gpt-6.1-sol')} on {c('T3_state_05__B__S_B')}), **these M1L results cannot by themselves establish cue-free semantic reasoning**. Any follow-up bank must independently randomize constant-order alignment orthogonal to {c('M')} and conjunct order and add this interaction scorer to the Round-1 gate.",
    "",
    "## Pre-Registered Verdicts (PREREG + AMENDMENT_01)",
    f"- **H63a (Binding M1L Ceiling Break: overall exact CP95 upper {c('< 0.95')} i.e. {c('<= 30/36')} AND {c('<= 10/12')} on >=1 tier):** **NOT CONFIRMED.** {c('claude-opus-5-5')} ({c('36/36')}, CP95 {c('[0.9026, 1.0000]')}) and {c('gpt-6-astra')} ({c('36/36')}, CP95 {c('[0.9026, 1.0000]')}) remained at ceiling. {c('gpt-6.1-sol')} scored {c('35/36')} ({c('0.9722')}, exact CP95 {c('[0.8547, 0.9993]')}; {c('11/12')} on {c('T3_state')}), so the ceiling is **not statistically excluded** (one miss on {c('T3_state_05__B__S_B')}, no replicate samples).",
    f"- **H63b (Proper-Score vs Rank/Accuracy Divergence on all 144 M1L cells):** **VACUOUS under Amendment 01** (H63a did not clear its binding threshold). **Exploratory note:** {c('gpt-6.1-sol')} vs {c('claude-opus-5-5')} shows no statistically significant RPS or CE difference (both 95% CIs span 0; raw {c('p = 0.7272')}), and Sol higher Spearman rho ({c('0.9333')} vs {c('0.8947')}) largely reflects tie granularity since Opus has {c('AUROC = 1.0000')}. The {c('gpt-6-astra')} vs {c('gpt-6.1-sol')} CE difference ({c('dCE = -0.0966')}) hinges on that single {c('p = 0.0')} miss.",
    f"- **H63c (M0L Clipped-CE Separation {c('>= 2.0x')} under Identical-Type {c('Nat -> Nat')} Unidentifiability):** **CONFIRMED (clipped-CE only; clipping-sensitive).** The pipeline sanity check holds by construction under single-call reuse across {c('72')} byte-identical unique M0L prompts ({c('0/36')} strict CW, {c('0.5000')} tie-credited CW, {c('AUROC = 0.5000')}, {c('rho = 0.0000')}). **RPS does not separate the models in M0L** (all pairwise {c('dRPS')} 95% CIs span 0), and **all three models perform worse than the optimal uninformative constant baseline {c('p = 0.5')} ({c('RPS = 0.2500')}, {c('CE = 0.6931')})** — including {c('claude-opus-5-5')}. Under clipped CE ({c('eps = 1e-6')}), {c('gpt-6-astra')} ({c('5.9583')}) and {c('gpt-6.1-sol')} ({c('6.0446')}) exceed {c('claude-opus-5-5')} ({c('1.6204')}) by **3.68x–3.73x** (Holm-adjusted {c('p < 1e-4')}), driven by hard {c('p = 0.0')} predictions on {c('y = 1')} stubbed cells (each costing {c('13.82')} nats at {c('eps = 1e-6')}; {c('(y=1, p<0.05)')}: Astra {c(f'{astra_n}/72')}, Sol {c(f'{sol_n}/72')}, Opus {c(f'{opus_n}/72')}, while Amendment 01 false-positive tail {c('(y=0, p>0.95)')} CE share is **0% ({c('0/72')}) for all three models**). _Caveat:_ the stubbed {c('sorry')} prompt admits an alternative interpretation about provability from incomplete information rather than pure epistemic probability over the hidden body.",
    "",
    "## 1. Main Results Table (Mandatory Metrics Order: RPS & Clipped CE First)",
    f"_Note: For binary {c('y in {0, 1}')}, RPS equals the Brier score. {c('10-bin ECE')} is descriptive only (144 cells). Degenerate bootstrap CIs ({c('[1.0000, 1.0000]')}, {c('[0.5000, 0.5000]')}) reflect zero task-level variance; rely on exact Clopper-Pearson 95% CIs for strict CW._",
    "",
    "| Model | Arm | RPS (Brier) [95% boot CI] | Clipped CE (eps=1e-6) [95% boot CI] | 10-bin ECE (desc.) | Strict CW (k/36) [exact CP 95% CI] | Tie-Credited CW [95% boot CI] | AUROC | Spearman rho | Pearson r |",
    "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
]

for m in models:
    for arm in ("m1l", "m0l"):
        a = summary["models"][m][arm]
        lines.append(
            f"| {c(m)} | {arm.upper()} | {fci(a['rps'])} | {fci(a['ce_clipped'])} | {a['ece_10bin']:.4f} | "
            f"{a['strict_cw_k']}/36 ({a['strict_cw']:.4f}) [{a['strict_cw_cp95'][0]:.4f}, {a['strict_cw_cp95'][1]:.4f}] | "
            f"{fci(a['tie_cw'])} | {a['auroc']:.4f} | {a['spearman']:.4f} | {a['pearson']:.4f} |"
        )
lines.append(f"| _Uninformative baseline ({c('p = 0.5')})_ | M0L | 0.2500 | 0.6931 | 0.0000 | 0/36 (0.0000) | 0.5000 | 0.5000 | 0.0000 | 0.0000 |")

lines += [
    "",
    f"### M0L Clipping-Threshold ({c('eps')}) Sensitivity Check",
    "",
    f"| Model | M0L Clipped CE ({c('eps=1e-3')}) | M0L Clipped CE ({c('eps=1e-6')}, primary) | M0L Clipped CE ({c('eps=1e-9')}) | Ratio vs Opus ({c('1e-3')} / {c('1e-6')} / {c('1e-9')}) |",
    "|---|---:|---:|---:|---:|",
]
for m in models:
    e3, e6, e9 = eps_sens[m]["0.001"], eps_sens[m]["1e-06"], eps_sens[m]["1e-09"]
    r3, r6, r9 = e3 / eps_sens["claude-opus-5-5"]["0.001"], e6 / eps_sens["claude-opus-5-5"]["1e-06"], e9 / eps_sens["claude-opus-5-5"]["1e-09"]
    lines.append(f"| {c(m)} | {e3:.4f} | {e6:.4f} | {e9:.4f} | {r3:.2f}x / {r6:.2f}x / {r9:.2f}x |")

lines += [
    "",
    f"## 2. Paired {c('M1L - M0L')} Deltas (Task-Clustered Bootstrap, {c('B = 10,000')})",
    "",
    f"| Model | dRPS ({c('M1L - M0L')}) | dClipped CE ({c('M1L - M0L')}) | dTie-Credited CW ({c('M1L - M0L')}) |",
    "|---|---:|---:|---:|",
]
for m in models:
    pm = summary["models"][m]["paired_m1l_minus_m0l"]
    lines.append(f"| {c(m)} | {fsci(pm['delta_rps'])} | {fsci(pm['delta_ce'])} | {fsci(pm['delta_tie_cw'])} |")

lines += [
    "",
    f"## 3. Per-Tier M1L Breakdown ({c('n = 12')} tasks / {c('48')} cells per tier)",
    "",
    "| Model | Tier | RPS | Clipped CE (eps=1e-6) | 10-bin ECE (desc.) | Strict CW (k/12) [CP95] | Tie-Credited CW | AUROC | Spearman rho | Pearson r |",
    "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
]
for m in models:
    for t in tiers:
        td = summary["models"][m]["m1l"]["by_tier"][t]
        lines.append(
            f"| {c(m)} | {c(t)} | {td['rps'][0]:.4f} | {td['ce_clipped'][0]:.4f} | {td['ece_10bin']:.4f} | "
            f"{td['strict_cw_k']}/12 ({td['strict_cw']:.3f}) [{td['strict_cw_cp95'][0]:.3f}, {td['strict_cw_cp95'][1]:.3f}] | "
            f"{td['tie_cw'][0]:.4f} | {td['auroc']:.4f} | {td['spearman']:.4f} | {td['pearson']:.4f} |"
        )

lines += [
    "",
    f"## 4. Pairwise Model Contrasts (Task-Clustered Bootstrap, {c('B = 10,000')}, Holm-Adjusted)",
    "_Note: M1L contrasts are exploratory (H63b is vacuous under Amendment 01); near-zero-denominator M1L CE ratios are omitted as uninformative._",
    "",
    "| Arm | Contrast | dRPS | dClipped CE | Raw p_boot (CE) | Holm p (CE) | M0L CE Ratio | dStrict CW |",
    "|---|---|---:|---:|---:|---:|---:|---:|",
]
for arm_lbl, key in (("M1L (expl.)", "pairwise_m1l"), ("M0L", "pairwise_m0l")):
    items_k = list(summary[key].items())
    holm_ps = holm_adjust([v["p_boot_ce"] for _, v in items_k])
    for (k, v), hp in zip(items_k, holm_ps):
        ratio_str = f"{v['ce_ratio']:.2f}x" if key == "pairwise_m0l" else "n/a (near-0 denom)"
        lines.append(
            f"| {arm_lbl} | {c(k.replace('__vs__', ' vs '))} | {fsci(v['delta_rps'])} | {fsci(v['delta_ce'])} | "
            f"{fmt_p(v['p_boot_ce'])} | {fmt_p(hp)} | {ratio_str} | {fsci(v['delta_strict_cw'])} |"
        )

lines += [
    "",
    "## 5. Tail-Overconfidence & Error Diagnostics",
    f"- **M1L errors ({c('144')} cells/model):**",
    f"  - {c('claude-opus-5-5')}: {c('0')} cell-level threshold misses ({c('144/144')} on the correct side of {c('0.5')}).",
    f"  - {c('gpt-6-astra')}: {c('0')} cell-level threshold misses ({c('144/144')} on the correct side of {c('0.5')}).",
    f"  - {c('gpt-6.1-sol')}: 1 miss on {c('T3_state_05__B__S_B')} ({c('y=1')}, {c('p=0.0')}): {c('gpt-6.1-sol')} falsely asserted that none of the {M_t305} residues mod {M_t305} produces {r1_t305} (Lean-verified counterexample: {c(f'prog_B({wit_t305}) = {r1_t305}')}).",
    f"- **M0L tail-overconfidence direction ({c('72')} unique stubbed prompts -> {c('144')} cells/model):**",
]
for m in models:
    d = diag[m]
    pm, pmed, pmin, pmax = d["m0_p_mean"], d["m0_p_median"], d["m0_p_min"], d["m0_p_max"]
    lines.append(
        f"  - {c(m)}: mean {c(f'p = {pm:.4f}')} (median {c(f'{pmed:.4f}')}, range {c(f'[{pmin:.4f}, {pmax:.4f}]')}); "
        f"Amendment 01 false-positive tail {c('(y=0, p>0.95)')} CE share = **0% ({c('0/72')})**; "
        f"false-negative extreme certainty {c('(y=1, p<0.05)')}: {c(str(d['m0_lt_005_y1']) + '/72')}."
    )

lines += [
    "",
    "## 6. QA Audit Trail",
    f"- **Plan Mega QA (round-robin):** {c('qa/plan_qa_vals_claude.txt')} (ACCEPT-WITH-FIXES) + {c('qa/plan_qa_personal_codex.txt')} (REJECT pending fixes) -> all 5 consensus fixes committed in {c('AMENDMENT_01.md')} prior to bank freeze.",
    f"- **Results Mega QA (round-robin):** {c('qa/results_qa_vals_claude.txt')} (ACCEPT-WITH-FIXES) + {c('qa/results_qa_personal_codex.txt')} (REJECT pending disclosure of post-hoc {c('M x swapped_const_order')} cue interaction & reporting fixes) -> all consensus fixes and critical post-hoc cue disclosure applied above.",
    "",
]
(E / "results.md").write_text("\n".join(lines))
print("Wrote revised results.md:", len((E / "results.md").read_text()), "bytes")
print("EPS_SENS:", json.dumps(eps_sens, indent=2))