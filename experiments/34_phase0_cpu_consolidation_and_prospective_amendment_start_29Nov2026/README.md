# Experiment 34: Phase 0 CPU consolidation and prospective T/A/H amendment (11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/README.md>

**TLDR:** This `$0` CPU experiment executes Experiment 33 Phase 0. It drafts the dated Experiment 02 prospective T/A/H split amendment, reproduces the Wave-2 power / sample-size curve (Experiment 30 still crosses at `m = 23`; Experiment 15 middle 80% power is still `13/49/234` and `37 [3-155]`; 80% power for the `0.0351` constant-bar effect under the Experiment 30 interval SD is `51`), runs a capped H3-free 5-fold nested-CV check of `h4_struct` and `FG8_3fam_struct + thm_ratio` on the frozen `445` ratings, and triages Experiment 23 plus Experiment 31/32 artifacts. Dropping the six legacy H2 calls does **not** beat `candidate-fsc-v1`. Adding `thm_ratio` to `FG8_3fam_struct` beats `FG8` on this opened panel but does **not** beat `candidate-fsc-v1` on the ranked probability score (RPS) interval. Experiment 23's VB256 rerun is stalled without committed outputs. No emails were sent and nothing was pushed.

**Date:** 11-29-2026. **As of:** 11-29-2026, America/Los_Angeles. CPU only. `$0`. No new model, API, Lean, or prover calls. Harness: Python 3.13, NumPy 2.5.5, SciPy 1.18.1. Repo at `origin/main` `418443b`.

Canonical write-up: [results.md](results.md). Amendment: [PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md](../02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md). Plan authority: [Experiment 33 PLAN.md](../33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md) §2.1 and the Phase 0 row, and [PRIORITY_2_VS_4_11-09-2026.md](../02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PRIORITY_2_VS_4_11-09-2026.md).

## What was executed

| Deliverable | Receipt |
| --- | --- |
| 1. Prospective T/A/H split and data-use amendment | [Exp 02 dated amendment](../02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md) (historical Exp 02 files were not overwritten) |
| 2. Reproducible Wave-2 power script (seeded, unit-tested) | [scripts/wave2_power.py](scripts/wave2_power.py), [tests/test_wave2_power.py](tests/test_wave2_power.py), [results/wave2_power_11-29-2026.md](results/wave2_power_11-29-2026.md) |
| 3. Capped H3-free 5-fold nested-CV check | [scripts/run_nested_cv.py](scripts/run_nested_cv.py), [tests/test_nested_helpers.py](tests/test_nested_helpers.py), [results/nested_cv_445_11-29-2026.md](results/nested_cv_445_11-29-2026.md) |
| 4. Experiment 23 triage and Experiment 31/32 verification | [scripts/verify_artifacts_and_triage.py](scripts/verify_artifacts_and_triage.py), [results/exp23_triage_and_exp31_32_verification_11-29-2026.md](results/exp23_triage_and_exp31_32_verification_11-29-2026.md) |

Run the tests and the three scripts from the repository root with a Python that has NumPy 2.5.5 and SciPy 1.18.1 (the Experiment 29 versions):

```text
python3 -m unittest experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/tests/test_wave2_power.py \
  experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/tests/test_nested_helpers.py
python3 experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/scripts/wave2_power.py
python3 experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/scripts/run_nested_cv.py
python3 experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/scripts/verify_artifacts_and_triage.py
```

## Bottom line (strict TRUE/FALSE)

On the already-opened `445`-rating panel, with 10,000-draw paired task-cluster bootstrap 95% intervals, seed 20261127:

| Hypothesis | Verdict |
| --- | --- |
| `h4_struct` (drop all 6 H2 calls) clears the fold-wise set-aware constant bar | **TRUE** (`works`; dRPS `-0.0443 [-0.0667, -0.0233]`) |
| `h4_struct` beats `candidate-fsc-v1` | **FALSE** (worse; dRPS `+0.0059 [+0.0011, +0.0112]`, interval entirely above 0) |
| `h4_struct` beats `FG8_3fam_struct` | **FALSE** (point worse; dRPS CI includes 0) |
| `FG8_3fam_struct + thm_ratio` clears the constant bar | **TRUE** (`works`; dRPS `-0.0558 [-0.0800, -0.0329]`) |
| `FG8_3fam_struct + thm_ratio` beats `candidate-fsc-v1` on RPS | **FALSE** (point better, `dRPS -0.0056 [-0.0151, +0.0030]`, interval includes 0) |
| `FG8_3fam_struct + thm_ratio` beats `FG8_3fam_struct` | **TRUE** (dRPS `-0.0057 [-0.0091, -0.0027]`; CE and TVD intervals also entirely below 0) |

These are diagnostics on `DEV_HISTORY_445`, not a sealed Wave-2 confirmation. Experiment 23 cannot be closed from local VB256 files: inputs and the drawn sample lists are present, but gate, variant, and judge outputs never landed. Experiments 31 and 32 at commits `009a492`, `d2dc60c`, and `0235691` exist and validate. Privacy scan of new Experiment 34 files: clean (no rater names, raw private ratings, or credentials).

**TLDR-end:** [ttj: exp 34 phase 0] Amendment drafted; power curve reproduced (`m=23` and `13/49/234`, with 80% power `51` for the 0.0351 effect); `h4_struct` loses to `candidate-fsc-v1`; `FG8 + thm_ratio` beats `FG8` but not `candidate-fsc-v1` on the RPS interval; Experiment 23 VB256 is stalled.
