# Mega QA Stage 2: Antigravity Carbon High Orchestrator (`gemini-pro-orchestrator`)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mega_11-29-2026/stage2_agy_carbon_orchestrator.md>

**TLDR:** Stage 2 read-only Mega QA audit by Antigravity CLI (`gemini-pro-orchestrator`, `--mode plan`) verified that 11/12 Stage 1 Major findings and 4/4 Minor findings were cleanly resolved, and caught **1 residual Major issue** (`dropped_most_theorems` and `weakened_props` still in Stratum 1 `<= 1.0/5` vs. rubric `1–3/5`) plus **3 Minor items** (`Exp 171` sibling pointer, `eq` bool exclusion + dynamic parity derivation, and `T10` in the May-2026 set)—all fixed before Stage 3.

**Date:** 11-29-2026
**Harness / Model / Mode:** `agy --new-project --dangerously-skip-permissions --mode plan` / `gemini-pro-orchestrator` (`Carbon High Orchestrator`)
**Base commit:** `10b4535c0ecae90c0189dcbebda25e614028307b`

## Findings reported by Stage 2

### Verdict

```text
VERDICT: FAIL
CRITICAL_ISSUES: 0
MAJOR_ISSUES: 1
MINOR_ISSUES: 3
STRUCTURAL: PASS
SUMMARY: Eleven of twelve Stage 1 Major findings and all four Minor findings were resolved cleanly, all external commit hashes/numbers/privacy checks verified, and all validator and unit tests pass. One residual Major issue remains from Stage 1 Major #1: PLAN.md still places gate-passing partial-coverage conditions (dropped_most_theorems and weakened_props) in Stratum 1 under a <= 1.0/5 Falsified trigger, contradicting the human 0–5 rubric, Exp 23 evidence, and the JSON kernel-rejected stratum key. Move those two conditions out of Stratum 1 into a rubric-aligned stratum and tighten the three minor citation/validator items before Stage 3.
```

### Stage 1 resolution audit

- **Resolved:** Stage 1 Majors `2..12` and Minors `1..4` (`100%` verified against `veribench@389c296d57`, `veribench@f2c6e4cecd`, `cert-judge` `66/70`, `correlation-is-not-trust@f87cdef`, `judge-reference-anchoring@c90a0d4`, `Exp 09` rubric, `Exp 02` `PRIORITY_2_VS_4`, `Exp 15/22/23/28/29/30`, and `Exp 31` PDF).
- **Partially resolved (residual Major 1):** `theorem_spam` had moved to Stratum 2 (`<= 3.0/5`), but `dropped_most_theorems` and `weakened_props` remained in Stratum 1 (`<= 1.0/5`).

### New findings (1 Major, 3 Minor)

1. **Major 1 (`PLAN.md` + `PROVER_TRIANGULATION_AND_GATES.json` Pillar 3 Stratum 1 vs. 2):** Move gate-passing partial-coverage attacks (`dropped_most_theorems`, `weakened_props`) out of Stratum 1 (`<= 1.0/5` `Falsified`) into Stratum 2 (`<= 3.0/5` and `>= 1.0` drop below `faithful_gold_copy`), restricting Stratum 1 (`<= 1.0/5`) to kernel/format/vacuity/shadowing/zero-coverage attacks (`sorry_proofs`, `false_axiom_proofs`, `vacuous_true_props`, `shadowed_names`, `shadowed_perm_sorted_pairwise`, `off_format_missing_sections`, `empty_file`).
2. **Minor 1 (`Exp 171` file pointer):** Cite both `RESULTS_11-12-2026.md` (`0/100` natural search) and `RESULTS_natural_truth_v8_adapters.md` (`51/51 T1, 0/51 T0` natural truth) under `veribench@389c296d57`.
3. **Minor 2 (`validate_plan.py` `eq` & dynamic parity):** Exclude `bool` coercion in `OPS["eq"]` and derive parity thresholds dynamically from the loaded manifest dict.
4. **Minor 3 (`RATING_FORM_SCHEMA.json#L208` May-2026 IDs):** Include `T10` alongside `T19, T23` (`May_2026_T10_T19_T23`) in the May-2026 label.

## Resolution log

All `1` Major and `3` Minor findings from Stage 2 were fixed across `PROVER_TRIANGULATION_AND_GATES.json`, `README.md`, `PLAN.md`, `scripts/validate_plan.py`, and `tests/test_plan.py` before launching Stage 3 (`Claude Fable 5.1 max`).
