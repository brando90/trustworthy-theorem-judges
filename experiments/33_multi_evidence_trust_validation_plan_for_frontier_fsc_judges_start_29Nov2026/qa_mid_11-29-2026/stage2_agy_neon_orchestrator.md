# Mid QA Stage 2: Antigravity Neon Orchestrator (`gemini-pro-orchestrator-neon`)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mid_11-29-2026/stage2_agy_neon_orchestrator.md>

**TLDR:** Stage 2 ultra-critical read-only Mid QA (`agy --model gemini-pro-orchestrator-neon --mode plan`) confirmed all baseline source receipts and Stage 1 fixes, and uncovered **2 Major issues** (degenerate 4-agent `τ-b >= 0.80` + opposing `no DT` vs. `DT` composite ordering in Pillar 6; undefined 3rd binary false-pass phrase + union/1-per-task ambiguity in Pillar 1B) plus **3 Minor items** (`T24` label, remaining per-file/order/outcome validator gaps, and `cert-judge` SHA pinning + `Exp 23` `13`-condition breakdown + `qa_mid` index entry)—all reconciled below.

**Date:** 11-29-2026
**Harness / Model / Mode:** `agy --new-project --dangerously-skip-permissions --mode plan` / `gemini-pro-orchestrator-neon` (`Orchestrator Neon`)
**Audited revision range:** `0235691..working-tree`

## Findings reported by Stage 2

### Verdict

```text
VERDICT: FAIL
CRITICAL_ISSUES: 0
MAJOR_ISSUES: 2
MINOR_ISSUES: 3
STRUCTURAL: PASS
SUMMARY: All baseline source numbers, Stage 1 phrasing/axiom fixes, deterministic validators, unit tests, AST complexity limits, and zero-rater-name/zero-email privacy scans pass cleanly against the actual internal and sibling-repo receipts. However, two blocking scientific gate defects remain: Pillar 6 sets Kendall τ-b >= 0.80 on only 4 agents (collapsing to τ-b = 1.0) while pairing standalone judge_rate directly against the multi-factor Smooth int_ref (DT) composite whose Opus-vs-Sol ranking opposes no-DT E_lean_checked_nv, and Pillar 1B introduces an undefined binary full-coverage decision false-pass metric alongside ambiguous Clopper-Pearson event/task-disjointness semantics. Fix those two gate specifications and tighten the three minor rater-exclusion, validator-parity, and index/pinning items before landing.
```

### Reconciliation log (2 Major, 3 Minor)

1. **Major 1 (`VB256` Pillar 6 4-agent degeneracy & `no DT` vs. `DT` composite):** Split Pillar 6 explicitly into (a) **`no DT` standalone operational acceptance** (`judge_rate = mean(E_judge/5.0)` primary and `mean(P_judge(score=5))` secondary across **`4 × 6 = 24` agent-by-split cells** vs. `E_lean_checked_nv`, requiring `24`-cell Kendall `τ-b >= 0.80` and `0` separated 4-agent reversals) and (b) **`DT` plug-in `Smooth`/`Harsh int_ref (DT)`** (`Exp 175` Table 3 substitution holding `O/DT/PBT/proofs` fixed, gating plug-in 4-agent `Smooth int_ref` Kendall `τ-b = 1.00` and unsaturated `Harsh <= 6/256`).
2. **Major 2 (Pillar 1B false-pass union & 1-per-task unit):** Removed the undefined third binary decision phrase and pinned the exact indicator `FP_cm = 1{P_judge(score = 5) >= 0.80 OR E[judge] >= 4.5}`, evaluated for `Trustworthy` on `>= 60` **distinct tasks (1 countermodel per task)** via exact one-sided 95% Clopper–Pearson upper bound `<= 0.05`.
3. **Minor 1 (`Exp 09` H-disjoint exclusions):** Replaced unverified `"declined/ineligible"` text with the verifiable roster exclusion across May-2026 (`T10, T19, T23`) and all `11-17-2026` `Exp 09` sheet recipients (`A1, T01–T30, V01, V02, V04`, including active `T05, T06, T08, T10, T12, V02, V04`) per `RATING_FORM_SCHEMA.json#L206-L208`.
4. **Minor 2 (`validate_plan.py` & `tests/test_plan.py` loopholes):** Checked `PLAN.md` and `README.md` individually (eliminating cross-file masking on `46 confirmed`, `0/100`, `drop at least 1.0 point`, and `PLAN.md:125 > 0.10`), enforced exact `target_b.outcomes` set, enforced threshold ordering invariants (`falsified > trustworthy`, `tost_lower < 0 < tost_upper < falsified`), added `promising(_or_incomplete)` to `MEASURED_CLAIM_RE`, and added matching unit tests.
5. **Minor 3 (Index, commit pins, named baseline, 13 conditions):** Added `qa_mid_11-29-2026/MID_QA_SYNTHESIS_11-29-2026.md` to `README.md`, pinned both `brando90/cert-judge@77cb965` references, named `Exp 29 candidate-fsc-v1` / pinned single-family `H4` as the `prior_frozen_baseline` candidates, and explicitly listed the `2` descriptive natural controls (`weak_prompt_natural`, `strict_prompt_natural`) accounting for all `13` `Exp 23` conditions (`1 + 7 + 3 + 2`).
