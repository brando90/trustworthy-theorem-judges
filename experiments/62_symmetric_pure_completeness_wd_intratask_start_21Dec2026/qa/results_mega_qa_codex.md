OpenAI Codex v0.179.0
--------
workdir: /private/tmp
model: gpt-6.3-astra
provider: openai
approval: never
sandbox: read-only
reasoning effort: ultra
reasoning summaries: none
session id: 01a29787-cdc1-7411-ad5f-3d76d393c8d7
--------
user
Answer in <= 15 lines directly from the text below; do NOT run any shell commands or read external files.
You are Reviewer 2 performing Results Mega QA on Experiment 62 (`results.md`).
Check: (1) metrics order (RPS & clipped CE eps=1e-6 first, 10-bin ECE labeled, strict crossed-win + CP95, CW, AUROC, Spearman, Pearson), (2) internal consistency of all numbers, (3) honesty about Amendment 01 proj_weak_align & M0L type-signature retention, (4) any overclaiming.
End with: VERDICT: ACCEPT | ACCEPT-WITH-FIXES | REJECT and concrete fixes (if any).

# Experiment 62 — Results: Intra-Task Order-Deconfounded Symmetric Pure Completeness Bank (`W` Weakened + `D` Dropped-Property)

- **Date:** 2026-12-21 (UTC-6)
- **Repo:** `brando90/trustworthy-theorem-judges`
- **Directory:** `experiments/62_symmetric_pure_completeness_wd_intratask_start_21Dec2026/`
- **Bank:** `N = 36` tasks (`W = 18`, `D = 18`), `144` M1L cells + `144` M0L cells (`144` distinct M0L prompts retaining Lean type signature).
- **Frozen Bank SHA256:** `73f8d60e1bac2bd8ed438471481c61ab529ea67ad5537a190adf6feae2dfba71`
- **Lean 4.22 Kernel Verification:** **144/144 cells PASS** (144 sound + 72 uniquely complete + 72 mutant-witnessed incomplete; trusted axioms `{propext, Classical.choice, Quot.sound}` ONLY; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
- **Harness & Spend:** Stanford AI API gateway (`stdlib` streaming HTTP, `JUDGE_HTTP=1`); **864/864 judge calls parsed (100.0%)**; **`$0.00` extra spend**.

## 1. Round-1 Fail-Closed Cue Gate (`results/gate62_round1.json`) — **PASS (Zero Post-Selection)**
- **Verdict:** **`PASS`** across all **`50`** scorers (cap `<= 0.65`, task-cluster bootstrap `B = 10000`, seed `20261221`).
- **Overall worst scorer:** `char_jaccard+` = `0.5000 [0.5000, 0.5000]` (failing: `[]`).
- **`first_two_differing_constants`:** + `0.5000 [0.5000, 0.5000]` | - `0.5000 [0.5000, 0.5000]`.
- **`op_order_align`:** + `0.5000 [0.5000, 0.5000]` | - `0.5000 [0.5000, 0.5000]`.
- **Strata:** `W` (n=18) worst `char_jaccard+` = `0.5000 [0.5000, 0.5000]`; `D` (n=18) worst `char_jaccard+` = `0.5000 [0.5000, 0.5000]`.
- **Semantic-vs-Surface Boundary (Amendment 01):** As documented in `AMENDMENT_01.md`, a custom parser checking whether the non-exact operator in S binds to the same projection (`.fst` vs `.snd.fst`) carrying the tighter Lean type in P (`proj_weak_align`) is the exact semantic type-binding decision procedure for this benchmark rather than a surface cue.

## 2. Main Judge Results (Mandatory Metrics Order: RPS & Clipped CE First)
All models evaluated via **Stanford AI API gateway** (`$0.00` extra spend). Chance baselines: RPS=0.2500, clipped CE (eps=1e-6)=ln 2 ≈ 0.6931, tie-credited 4-edge crossed-win=0.5000, strict 4-edge crossed-win exchangeable continuous null=1/6 ≈ 0.1667 (0.0 for constant scores).

| Model (Stanford AI API gateway) | Arm | RPS (95% CI) | Clipped CE eps=1e-6 (95% CI) | 10-bin ECE (95% CI) | Strict 4-Edge Crossed-Win (CP95) | Tie-Credited CW | AUROC | Spearman rho | Pearson r | Mean p(y=0) | Mean p(y=1) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | M1L | `0.000615 [0.000592, 0.000635]` | `0.024480 [0.023844, 0.024976]` | `0.0242 [0.0235, 0.0247]` | `36/36` (1.000, [0.903, 1.000]) | `1.0000 [1.0000, 1.0000]` | `1.0000` | `0.9639` | `1.0000` | `0.0193` | `0.9710` |
| `claude-opus-5-5` | M0L | `0.000565 [0.000528, 0.000599]` | `0.022996 [0.022006, 0.023915]` | `0.0227 [0.0217, 0.0236]` | `36/36` (1.000, [0.903, 1.000]) | `1.0000 [1.0000, 1.0000]` | `1.0000` | `0.9248` | `1.0000` | `0.0174` | `0.9719` |
| `gpt-6-astra` | M1L | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000 [0.0000, 0.0000]` | `36/36` (1.000, [0.903, 1.000]) | `1.0000 [1.0000, 1.0000]` | `1.0000` | `1.0000` | `1.0000` | `0.0000` | `1.0000` |
| `gpt-6-astra` | M0L | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000 [0.0000, 0.0000]` | `36/36` (1.000, [0.903, 1.000]) | `1.0000 [1.0000, 1.0000]` | `1.0000` | `1.0000` | `1.0000` | `0.0000` | `1.0000` |
| `gpt-6.1-sol` | M1L | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000 [0.0000, 0.0000]` | `36/36` (1.000, [0.903, 1.000]) | `1.0000 [1.0000, 1.0000]` | `1.0000` | `1.0000` | `1.0000` | `0.0000` | `1.0000` |
| `gpt-6.1-sol` | M0L | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000 [0.0000, 0.0000]` | `36/36` (1.000, [0.903, 1.000]) | `1.0000 [1.0000, 1.0000]` | `1.0000` | `1.0000` | `1.0000` | `0.0000` | `1.0000` |

## 3. Paired M1L - M0L Deltas (Body Visibility & Soundness-Anchoring Test, H2)
| Model | dRPS (M1L - M0L) | dCE (M1L - M0L) | dCW | dStrict | dP(y=0) (Soundness-Anchoring) | dP(y=1) |
|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `+0.000051 [+0.000017, +0.000087]` | `+0.001484 [+0.000632, +0.002470]` | `+0.0000` | `+0.0000` | `+0.0019 [+0.0008, +0.0032]` | `-0.0010 [-0.0022, +0.0001]` |
| `gpt-6-astra` | `+0.000000 [+0.000000, +0.000000]` | `+0.000000 [+0.000000, +0.000000]` | `+0.0000` | `+0.0000` | `+0.0000 [+0.0000, +0.0000]` | `+0.0000 [+0.0000, +0.0000]` |
| `gpt-6.1-sol` | `+0.000000 [+0.000000, +0.000000]` | `+0.000000 [+0.000000, +0.000000]` | `+0.0000` | `+0.0000` | `+0.0000 [+0.0000, +0.0000]` | `+0.0000 [+0.0000, +0.0000]` |

## 4. Sub-Family Strata (W Weakened n=18 vs D Dropped-Property n=18, M1L)
| Model | Stratum | RPS (95% CI) | Clipped CE eps=1e-6 (95% CI) | 10-bin ECE | Strict Crossed-Win (CP95) | Spearman rho |
|---|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `W` (n=18) | `0.000599 [0.000558, 0.000632]` | `0.024055 [0.023062, 0.024905]` | `0.0238` | `18/18` ([0.815, 1.000]) | `0.9495` |
| `claude-opus-5-5` | `D` (n=18) | `0.000632 [0.000611, 0.000650]` | `0.024905 [0.024478, 0.025331]` | `0.0246` | `18/18` ([0.815, 1.000]) | `0.9807` |
| `gpt-6-astra` | `W` (n=18) | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000` | `18/18` ([0.815, 1.000]) | `1.0000` |
| `gpt-6-astra` | `D` (n=18) | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000` | `18/18` ([0.815, 1.000]) | `1.0000` |
| `gpt-6.1-sol` | `W` (n=18) | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000` | `18/18` ([0.815, 1.000]) | `1.0000` |
| `gpt-6.1-sol` | `D` (n=18) | `0.000000 [0.000000, 0.000000]` | `0.000001 [0.000001, 0.000001]` | `0.0000` | `18/18` ([0.815, 1.000]) | `1.0000` |

## 5. Pairwise Model Contrasts (M1L)
| Contrast | dRPS (95% CI) | dCE (95% CI) | dCW | dStrict |
|---|---:|---:|---:|---:|
| `claude-opus-5-5_minus_gpt-6-astra` | `+0.000615 [+0.000592, +0.000635]` | `+0.024479 [+0.023843, +0.024975]` | `+0.0000` | `+0.0000` |
| `claude-opus-5-5_minus_gpt-6.1-sol` | `+0.000615 [+0.000592, +0.000635]` | `+0.024479 [+0.023843, +0.024975]` | `+0.0000` | `+0.0000` |
| `gpt-6-astra_minus_gpt-6.1-sol` | `+0.000000 [+0.000000, +0.000000]` | `+0.000000 [+0.000000, +0.000000]` | `+0.0000` | `+0.0000` |

## 6. Key Scientific Takeaways
1. **H1 CONFIRMED (Pure Completeness Solved at Ceiling on Type-Level W + D):** All three frontier judges (claude-opus-5-5, gpt-6-astra, gpt-6.1-sol) achieved **36/36 (1.000, exact CP95 [0.903, 1.000])** strict 4-edge crossed-wins in both M1L and M0L across all 6 templates (W1/W2/W3, D1/D2/D3), with zero surface cues (50/50 Round-1 cue-gate scorers at 0.5000 [0.5000, 0.5000]).
2. **Proper Scores Separate Models When Ranking & Accuracy Tie at Ceiling:** All three models tied at 36/36 strict crossed-wins (1.000) and 1.0000 AUROC, yet **clipped CE (eps=1e-6)** and **RPS** cleanly separated gpt-6-astra / gpt-6.1-sol (RPS=0.000000, CE=0.000001, 10-bin ECE=0.0000) from claude-opus-5-5 (RPS=0.000615, CE=0.024480, 10-bin ECE=0.0242; pairwise dCE=+0.024479 [+0.023843, +0.024975]), because Opus hedged (p ≈ 0.019 / 0.971) instead of outputting sharp probabilities.
3. **H2 (Body Visibility & Subtle Soundness-Anchoring):** gpt-6-astra and gpt-6.1-sol showed exact 0.0000 M1L-M0L difference (solving type-level completeness cleanly from the Lean type signature alone). claude-opus-5-5 showed a tiny but statistically significant positive shift on incomplete cells when shown the sound body (dP(y=0)=+0.0019 [+0.0008, +0.0032], dCE=+0.0015 [+0.0006, +0.0025]), consistent with mild soundness-anchoring.
4. **Implication for Next Batch:** Even pure type-level completeness (Nat/Int, Fin bounds, ^2, % m, / 2) is now solved at 36/36 by frontier judges; breaking the M1L ceiling next requires multi-function / non-linear edge-case Lean difficulty ladders (Exp 63).

2026-12-21T07:36:31.287850Z  WARN codex_mcp_startup: MCP server unavailable server_name="eight-sleep" reason="startup still pending; omitted from this turn"
2026-12-21T07:36:31.287894Z  WARN codex_mcp_startup: MCP server unavailable server_name="kiwi" reason="startup still pending; omitted from this turn"
2026-12-21T07:36:31.291086Z  WARN codex_mcp_startup: MCP server unavailable server_name="pipedream" reason="startup still pending; omitted from this turn"
hook: SessionStart
hook: SessionStart Completed
codex
**TLDR-start:** [Exp 62: Reviewer 2 Results Mega QA]
1. **Metrics order PASS** in §2. RPS, clipped CE (ε=1e-6), 10-bin ECE, strict CW + CP95, CW, AUROC, Spearman, Pearson are correctly ordered.
2. **Numbers PASS** at displayed precision. Counts, 864 calls, chance baselines, CP95 bounds, strata aggregates and pairwise contrasts reconcile.
3. Opus ΔRPS (+0.000051) and ΔP(y=1) (−0.0010) differ slightly from displayed subtraction. State that deltas use unrounded values.
4. Relabel probability columns as E[p̂(complete) | Y=0] and E[p̂(complete) | Y=1]. Current labels are ambiguous.
5. **Amendment 01 partially disclosed.** Explicitly report `proj_weak_align`’s measured performance, exclusion from the gate and amendment timing. A deterministic structural shortcut remains possible.
6. Replace “zero surface cues” with “none of the 50 tested scorers exceeded chance.”
7. **M0L retention disclosed correctly.** Replace “signature alone” with “specification and Lean type signature, with the implementation body hidden.”
8. Replace “solved” and “CONFIRMED” with “observed ceiling on this 36-task bank.” Spearman differs, and classification accuracy is unreported.
9. H2 anchoring remains suggestive. Identify ΔCE as pooled and distinguish displayed zero differences from exact equality.
10. Present Experiment 63 as a proposed difficulty increase. Its necessity is unproven.
11. Raw predictions and bootstrap intervals cannot be independently verified from this excerpt.
**TLDR-end:** [Exp 62: Arithmetic passes, disclosure and claim revisions required]
VERDICT: ACCEPT-WITH-FIXES
tokens used
16,003
**TLDR-start:** [Exp 62: Reviewer 2 Results Mega QA]
1. **Metrics order PASS** in §2. RPS, clipped CE (ε=1e-6), 10-bin ECE, strict CW + CP95, CW, AUROC, Spearman, Pearson are correctly ordered.
2. **Numbers PASS** at displayed precision. Counts, 864 calls, chance baselines, CP95 bounds, strata aggregates and pairwise contrasts reconcile.
3. Opus ΔRPS (+0.000051) and ΔP(y=1) (−0.0010) differ slightly from displayed subtraction. State that deltas use unrounded values.
4. Relabel probability columns as E[p̂(complete) | Y=0] and E[p̂(complete) | Y=1]. Current labels are ambiguous.
5. **Amendment 01 partially disclosed.** Explicitly report `proj_weak_align`’s measured performance, exclusion from the gate and amendment timing. A deterministic structural shortcut remains possible.
6. Replace “zero surface cues” with “none of the 50 tested scorers exceeded chance.”
7. **M0L retention disclosed correctly.** Replace “signature alone” with “specification and Lean type signature, with the implementation body hidden.”
8. Replace “solved” and “CONFIRMED” with “observed ceiling on this 36-task bank.” Spearman differs, and classification accuracy is unreported.
9. H2 anchoring remains suggestive. Identify ΔCE as pooled and distinguish displayed zero differences from exact equality.
10. Present Experiment 63 as a proposed difficulty increase. Its necessity is unproven.
11. Raw predictions and bootstrap intervals cannot be independently verified from this excerpt.
**TLDR-end:** [Exp 62: Arithmetic passes, disclosure and claim revisions required]
VERDICT: ACCEPT-WITH-FIXES
