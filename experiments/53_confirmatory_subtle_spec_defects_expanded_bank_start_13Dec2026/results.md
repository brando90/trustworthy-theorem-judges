# Exp 53 results: the confirmatory spec-defect test was stopped before any judge call; the single-site defect families are locally checkable (12-14-2026, PT)

**Bottom line.**
- **Verdict: INCONCLUSIVE (not run).** The confirmatory test never ran. No judge scored any of the 114 new tasks.
- Before any judge call, both plan reviewers returned NO-GO (Cursor CLI `grok-4.7-high`; agy `gemini-4-carbon`, high effort). We then confirmed their objection without any model:
  - single-item parsers that read only the candidate Lean file (no Python, no gold) rank the defect above its matched control in ~100% of within-task pairs;
  - on the Lean-validated Exp 53 bank: W guard-gap **1.000 [1.000, 1.000]** (16 tasks), O offset-strength **1.000 [1.000, 1.000]** (35 tasks), D declaration count **0.983 [0.944, 1.000]** (29 tasks);
  - on the already-judged Exp 50 Amendment 02 bank: W 1.000 (2 tasks), O 0.958 [0.875, 1.000] (6 tasks).
- So matched-pair "detection" on these single-site families cannot show that a judge checks a spec against its program. The pre-registered "(win − best cue win) > 0" criterion cannot be met even by an oracle.
- **Stage B** (exploratory; 213 calls, Stanford gateway, included usage) re-scored the 71 Amendment 02 items with every executable body stubbed out and no Python ("code-body-blind" M0s).
  - Judges rank defects above controls **just as well without the program**. Opus matched win: M0s 0.907 [0.781, 1.000] vs M1 0.898 [0.775, 1.000]. Paired M1 − M0s = −0.009 [−0.158, +0.118]. Astra −0.005, Sol +0.069; all intervals include 0.
  - The program mainly **lowers false alarms**: Opus 0.34 vs 0.47, Astra 0.43 vs 0.64, Sol 0.42 vs 0.66. Paired M1 − M0s ΔRPS: Opus −0.052 [−0.128, +0.024], Astra −0.128 [−0.267, +0.019], Sol −0.151 [−0.312, +0.019].
  - By the pre-specified reading, every model is "unresolved at 24 tasks": Opus meets M0s win ≥ 0.85, but its M1 − M0s upper bound of 0.118 is above 0.10.
  - What Stage B adds: the Amendment 02 ranking does not need the program, which is consistent with local checkability.

Links: PREREG `PREREG.md` (Amendment 01 at the end); `PREREG_STAGE_B.md`; plan QA `PLAN_QA_12-13-2026.md`; v2 design `DESIGN_V2.md`; gold audit `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`.

## 1. Pre-registered metrics (Stage B, M1 vs M0s; RPS/CE first, then win, AUROC and Spearman)

Shared settings:
- **Items:** 71 Exp 50 Amendment 02 items on 24 cs_set tasks, already judged in M1 on 12-13, so no new task was used.
- **Bootstrap:** task-cluster, B = 10,000, seed 20261213, 95% intervals. Δ is the judge minus the leave-one-task-out constant; negative is better.
- **Models and harness:** claude-opus-5-5, gpt-6-astra and gpt-6.1-sol via the Stanford AI API gateway (stdlib streaming HTTP) on skampere1. One call per item per mode, 0 retries needed, 0 missing.

| judge | mode | ΔRPS vs constant | ΔCE vs constant | matched win (W/D/O pooled) | win W / D / O | catch W / D / O | false alarm (53 controls) | AUROC | pair tie rate |
|---|---|---|---|---|---|---|---|---|---|
| claude-opus-5-5 | M1 (Python + full Lean) | +0.030 [−0.079, +0.171] | +0.077 [−0.197, +0.426] | 0.898 [0.775, 1.000] | 1.00 / 0.65 / 1.00 | 2/3, 3/7, 8/8 | 0.34 [0.13, 0.57] | 0.790 | 0.18 |
| claude-opus-5-5 | M0s (stubs, no Python) | +0.082 [−0.040, +0.224] | +0.195 [−0.112, +0.550] | 0.907 [0.781, 1.000] | 1.00 / 0.73 / 1.00 | 3/3, 4/7, 8/8 | 0.47 [0.25, 0.68] | 0.851 | 0.09 |
| gpt-6-astra | M1 | +0.166 [+0.000, +0.389] | +1.050 [+0.330, +1.991] | 0.750 [0.583, 0.909] | 1.00 / 0.60 / 0.83 | 3/3, 4/7, 8/8 | 0.43 [0.24, 0.64] | 0.726 | 0.27 |
| gpt-6-astra | M0s | +0.294 [+0.126, +0.485] | +1.684 [+0.947, +2.472] | 0.755 [0.588, 0.917] | 0.63 / 0.60 / 0.83 | 3/3, 6/7, 8/8 | 0.64 [0.42, 0.83] | 0.714 | 0.41 |
| gpt-6.1-sol | M1 | +0.153 [−0.030, +0.395] | +1.002 [+0.219, +2.013] | 0.833 [0.688, 0.964] | 1.00 / 0.80 / 0.83 | 3/3, 4/7, 8/8 | 0.42 [0.20, 0.65] | 0.725 | 0.23 |
| gpt-6.1-sol | M0s | +0.305 [+0.136, +0.499] | +1.713 [+0.975, +2.506] | 0.764 [0.611, 0.917] | 0.75 / 0.60 / 0.83 | 3/3, 6/7, 8/8 | 0.66 [0.44, 0.85] | 0.723 | 0.41 |

Paired M1 − M0s, same items:

| judge | Δ win | Δ RPS | Spearman(M1, M0s) |
|---|---|---|---|
| claude-opus-5-5 | −0.009 [−0.158, +0.118] | −0.052 [−0.128, +0.024] | 0.81 |
| gpt-6-astra | −0.005 [−0.179, +0.162] | −0.128 [−0.267, +0.019] | 0.78 |
| gpt-6.1-sol | +0.069 [−0.113, +0.237] | −0.151 [−0.312, +0.019] | 0.61 |

The gold-free parsers on the same M0s strings score W 1.000, O 0.958 and D 0.70. TVD does not apply to binary labels.

## 2. Bank, clusters and the pre-registered cue gate (no model)

- **Source tasks and validation:** 114 new VeriBench tasks (easy, HumanEval and realcode splits). Lean 4.22.0 on skampere1 CPU; per-task logs and receipts are in `results/lean_receipts53/` and `results/validated_parts/`.
- **Frozen bank** (`results/bank53_frozen.json`): 203 items on 46 tasks (easy 45, HumanEval 27, realcode 8 defect items). The other 68 tasks yielded no Lean-verified defect.
- **Verified task clusters, all / primary:** W 16 / 15, D 29 / 26, O 35 / 31. O uses the O2 token-matched rebuild. This meets the brief's target of ≥ 10 in each family numerically.
- **Pre-registered gate (primary set):**
  - W NOT BUILT: token bag matched win 0.867.
  - D NOT BUILT: token bag 1.000, char length 1.000, Prop-def count 0.904.
  - O BUILT: every listed cue ≤ 0.65; the token bag is 0.44 after the O2 rebuild, down from 0.93.
- **Gate outcome:** confirmatory analysis is not allowed (fewer than 2 BUILT families). With the pattern parsers added (plan-QA consensus), all three families are locally checkable (`results/pattern_baselines53.json`).

## 3. Gold-completeness audit (Lean point mutants; no human audit has happened)

| set | COMPLETE_ON_POINT_MUTANTS | UNDETERMINED | INCOMPLETE_WITNESS |
|---|---|---|---|
| Exp 53 new tasks (114) | 74 | 36 | 4 |
| Amendment 02 tasks (24) | 17 | 7 | 0 |

- **The audit recovers 0 of the 7 golds the Amendment 02 judges flagged.** Tasks 13, 23 and 24 come out COMPLETE; tasks 04, 08, 12 and 14 come out UNDETERMINED.
- Cursor's validation bar was ≥ 5/7, so this point-mutant audit is too weak to define "correct gold". Mutants like `output + 1` or `0` cannot reveal a missing relation, such as `isPrime` never being tied to `Nat.Prime`.
- **For a human to confirm:** the 4 INCOMPLETE_WITNESS new tasks (easy__10_MyEvenSumParity, easy__31_count_even_digits, humaneval_15_string_sequence, humaneval_44_change_base) and the 7 Amendment 02 judge-flagged tasks. The list with witnesses is in `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`.

## 4. QA consensus

**Plan QA round 1 (Exp 53 bank): NO-GO from both reviewers.** Both found:
- W perfectly separated by the guard gap;
- O separated by edit tokens or the `+ 1` shape;
- D separated by declaration counts.

Cursor also asked for:
- kernel proofs for the CW/CD controls;
- primary set = COMPLETE only;
- validating the audit on the 7 known bad golds;
- `decide`-only O labels;
- a single Opus arm.

agy also found:
- witnesses at inputs where `Pre` is false;
- `*_func`/`*_imp` twins;
- ignored `def Post` bundles;
- 14/114 tasks overlapping cs_set.

The agy review was partial because of a print timeout.

**Plan QA round 2:**
- **v2 crossed 2×2: REDESIGN (both).** The program–spec token-agreement interaction is a two-text cue at ceiling. Completeness cannot be crossed.
- **Option B / Stage B: RUN (both)**, with fixes, all applied.

**Disagreement:** scope only. Cursor said stop and pre-register later; agy said fixable tonight. We made no judge calls on Exp 53 items and ran only the CPU work plus Stage B.

Results QA: see `qa/results_qa_12-14-2026/` (added after this file was first committed).

## 5. Spend (exact)

- **Gemini API (pay-per-call):** $0.00 for Exp 53. No Gemini call was made.
- **Correction for Exp 50 Amendment 02:** gemini-4-argon used 142 calls, 304,445 input, 8,847 output and 6,827 thinking tokens. That is **$1.53** at the $4 / $20 per 1M list price, not the $0.4–1 reported earlier.
- **Stanford AI API gateway** (included usage): 213 calls, 213 attempts:
  - Opus: 100,534 input / 27,008 output tokens;
  - Astra: 65,997 / 6,717;
  - Sol: 65,997 / 7,757.
- **Smoke test:** 3 Opus calls, included in the 213 above (resumed).
- **QA:** Cursor CLI and agy on Brando's Mac, included usage. 4 reviews, one of them partial.
- **Compute:** skampere1 CPU for the Lean labels. No Cursor cloud, Sherlock, FarmShare or Llama 4.

## 6. What this means for the project hypothesis

- Part 3 (human ratings, Exp 50 Stage A) is unchanged: judges beat the constant but are not shown to be within the human margin.
- Parts 1–2 (spec-defect detection with few false alarms) remain **INCONCLUSIVE**. The synthetic single-site families used so far (Exp 51, Amendment 02, Exp 53) cannot test them, because a program-free parser solves them.
- A valid test needs the defect and the control to share both the edit and the surface. The crossed design is the candidate, but QA says it still needs a new S′ generator and an aligner baseline (`DESIGN_V2.md`).
