# Mid QA Stage 1: Antigravity Carbon High Orchestrator (`gemini-pro-orchestrator`)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mid_11-29-2026/stage1_agy_carbon_orchestrator.md>

**TLDR:** Stage 1 read-only Mid QA audit (`agy --model gemini-pro-orchestrator --mode plan`) across `0235691..97a2e61` returned **PASS** (`0` Critical, `0` Major, `3` Minor non-blocking polish/hardening items, `STRUCTURAL: PASS`), confirming all Stage 3 Mega QA fixes, the `32 -> 33` renumber, and `d2dc60c..0235691` integrations against actual internal and sibling-repo receipts.

**Date:** 11-29-2026
**Harness / Model / Mode:** `agy --new-project --dangerously-skip-permissions --mode plan` / `gemini-pro-orchestrator` (`Carbon High Orchestrator`)
**Audited revision range:** `0235691..97a2e61`

## Findings reported by Stage 1

### Verdict

```text
VERDICT: PASS
CRITICAL_ISSUES: 0
MAJOR_ISSUES: 0
MINOR_ISSUES: 3
STRUCTURAL: PASS
SUMMARY: All 5 Major and 4 Minor Stage 3 Mega QA fixes, the post-rebase renumber (32 -> 33), and the integration of commits d2dc60c, 009a492, and 0235691 verify cleanly against the actual internal and sibling-repo source receipts. All deterministic checks (validate_plan.py, 8/8 unit tests, check_project.py, git diff --check), AST complexity limits (CC <= 9), and zero-rater-name/zero-email privacy scans pass. Three minor non-blocking polish/hardening items remain (stale pre-009a492 phrasing in README.md:15, subset-vs-exact check on Target B allowed_axioms, and two optional validator parity hooks).
```

### Minor items reconciled after Stage 1

1. **Stale pre-`009a492` phrasing (`README.md:15`):** Updated bullet 2 so it distinguishes the recovered plotting-script CSV (`Spearman 0.707 / Pearson 0.694` on `11`, `0.269 / 0.325` on all `41`) from the separate 10-run sensitivity series (`+0.718 / 0.019` on `11` and `-0.251 / -0.022` on `41`).
2. **Exact `allowed_axioms` set check (`scripts/validate_plan.py` & `tests/test_plan.py`):** Changed `allowed_axioms` verification to exact equality against `{"propext", "Classical.choice", "Quot.sound"}` and added a negative unit test rejecting extra non-standard axioms.
3. **Additional parity hooks (`scripts/validate_plan.py`):** Added `exp171_provisional_5_pairs_excluded_unless_confirmed` to `PILLAR_RULES` and added `>= 1.0 drop` + `"46 confirmed"` to parity markers.
