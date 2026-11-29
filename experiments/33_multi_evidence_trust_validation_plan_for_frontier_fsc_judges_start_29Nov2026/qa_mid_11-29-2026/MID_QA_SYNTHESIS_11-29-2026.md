# Mid QA Synthesis — Experiment 33 (11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mid_11-29-2026/MID_QA_SYNTHESIS_11-29-2026.md>

**TLDR:** Completed 2-stage post-landing Mid QA (`mid qa carbon high orch`) across `0235691..working-tree` on [experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/](../README.md) and [experiments/README.md](../../README.md). Stage 1 (`agy gemini-pro-orchestrator`) returned `PASS (0/0/3)` and Stage 2 stepped up one tier smarter (`agy gemini-pro-orchestrator-neon`) returned `FAIL (0/2/3)`; both Major and all Minor findings were resolved cleanly and verified deterministically before landing.

**Date:** 11-29-2026
**QA Base Commit:** `0235691` (`main` prior to `97a2e61`)

## Stage ledger

| Stage | Harness / Client | Model & Mode | Audited Scope | Verdict (Crit / Maj / Min / Structural) | Report |
| --- | --- | --- | --- | --- | --- |
| **Stage 1** | `agy --mode plan` | `gemini-pro-orchestrator` (`Carbon High`) | `0235691..97a2e61` | **PASS** (`0 / 0 / 3 / PASS`) — all 3 minor items fixed before Stage 2 | [stage1_agy_carbon_orchestrator.md](stage1_agy_carbon_orchestrator.md) |
| **Stage 2** | `agy --mode plan` | `gemini-pro-orchestrator-neon` (`Orchestrator Neon`) | `0235691..stage1-fixes` | **FAIL** (`0 / 2 / 3 / PASS`) — both Majors + 3 Minors reconciled & verified below | [stage2_agy_neon_orchestrator.md](stage2_agy_neon_orchestrator.md) |

## Reconciled changes & verification

- Fixed Stage 1's 3 minor items (`README.md:15` Slim series clarification, exact `allowed_axioms` set equality in `validate_plan.py` + `tests/test_plan.py`, `exp171_provisional_5_pairs_excluded_unless_confirmed` + `>= 1.0 drop` / `46 confirmed` parity).
- Fixed Stage 2's 2 Major + 3 Minor items: separated `no DT` `24`-cell Kendall `τ-b >= 0.80` vs. plug-in `DT` `4`-agent `Smooth int_ref (DT)` `τ-b = 1.00`, pinned union event `FP_cm = 1{P(5) >= 0.80 OR E >= 4.5}` across `>= 60` distinct tasks (1 countermodel per task), replaced unverified `T24` rationale with uniform packet-exposed `Exp 09` exclusion, closed cross-file parity masking / ordering / `outcomes` / `Promising` validator loopholes, pinned `brando90/cert-judge@77cb965`, named `candidate-fsc-v1` / `H4` baseline candidates, listed all `13` `Exp 23` conditions, and indexed `qa_mid_11-29-2026/`.
- Verified after last edit with zero failures: `validate_plan.py` (`PASS`), `tests/test_plan.py`, AST complexity (`CC <= 10`, `< 50` lines), `scripts/check_project.py` (`PASS`), `git diff --check`, and `0` rater names/emails.
