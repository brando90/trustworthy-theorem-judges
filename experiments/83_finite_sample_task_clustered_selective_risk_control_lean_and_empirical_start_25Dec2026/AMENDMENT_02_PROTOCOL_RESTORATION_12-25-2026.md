# Experiment 83 Amendment 02 — Protocol Restoration (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/AMENDMENT_02_PROTOCOL_RESTORATION_12-25-2026.md>

**Date:** 12-25-2026
**Status:** **SUPERSEDED POST-RUN by [Amendment 03](AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md)**; the prospective text below is preserved for audit, but its floor p-value is invalid for general fractional bounded losses and its verdicts are not risk-control conclusions.
**Actual verified base:** `82ed00c5ff4087557fb887746c9f0e4d2846459c`

## Decision and timing
**Restore the four-panel empirical protocol where frozen inputs permit, prospectively narrow the formal claim, and explicitly operationalize under-specified choices.** `PREREG.md` remains immutable. `AMENDMENT_01` did not validly replace it: changing Experiments 50/68/70/81 to 50/79/synthetic and substituting five deterministic lemmas plus a published bound did not prove the claimed probability theorem.

The initial version of this amendment was written before any new computation. This clarification was added before any restored benchmark split or Lean build and before any H83 panel outcome was observed. A 450-case exact binomial boundary check of the Python p-value had run; it inspected no panel outcome. Exp79 and synthetic outputs are secondary diagnostics and cannot fill missing preregistered cells. No original result is rewritten retroactively.

## Prospective formal-claim narrowing
The original finite-sample task-clustered Fixed-Sequence Learn-Then-Test probability statement will **not** be represented as proved in Lean. The formal deliverable is limited to the five existing deterministic declarations in `lean/ClusteredRiskControl.lean`, compiled under Lean 4.22.0 with declaration-level axiom receipts:

- `channel1_zero_false_alarms`
- `channel2_reffree_zero_false_alarms`
- `dual_channel_zero_false_alarms`
- `cluster_sum_bounded`
- `fixed_sequence_first_unsafe`

Only the last two concern risk-control algebra/combinatorics; the first three are separate witness-certification lemmas. None formalizes independence, a valid probability p-value, or a population-risk bound. Comments, scripts, tables, and reports must not call the probability bound “Theorem 1, Ours” or claim that these declarations prove finite-sample risk control. The Hoeffding–Bentkus calculation remains a Python implementation of an external method, not a new Lean theorem. A separate narrowed-claim record and build/axiom receipts are required.

## Restored empirical gate and prospective lane mapping
- Benchmarks: Experiments **50, 68, 70, and 81**. The preregistration names these panels but does not specify model/arm lanes for 68/70/81; the following mapping is therefore a **new prospective operationalization**, not a recovered original choice.
- Splits: **1,000** random 50/50 task-disjoint calibration/test splits per benchmark and alpha. The same saved split indices are used for clustered and naive methods and across all three alpha values within a benchmark.
- Alpha grid retained from the existing script and fixed before panel computation: **0.05, 0.10, 0.15**. Delta is **0.05**.
- Full prospective denominator: **4 × 3 × 1,000 = 12,000 split evaluations per method**. Input missingness remains visible in the item denominator and hypothesis verdicts.
- Seeds are fixed before outcome inspection: Exp50 `2026122583`; Exp68 `2026125583`; Exp70 `2026126583`; Exp81 `2026127583`; secondary Exp79 `2026123583`; secondary finite population `2026124583` with population seed `2026125360`.

| Panel | Frozen score and loss mapping | Expected input denominator | Prospective limitation |
|---|---|---:|---|
| Exp50 | Astra H4 normalized probability mass at ratings 4+5; defect = mean human rating `<= 3` | 175 items, 50 tasks, 449 ratings | None found; all 175 Astra predictions load. |
| Exp68 | Astra `default_m1l` `p`; defect = `1 - y` | 96 items, 24 tasks | None found; all 96 predictions load. |
| Exp70 | Astra `default_m1l` `p`; defect = `1 - y` | 64 items, 16 tasks | Only 63 predictions load. Missing `default_m1l__T3_state_interval_01_contains__A__S_B`; available-case metrics use 63 items and the original full-panel cell remains unresolved. No score is imputed. |
| Exp81 | Astra `M1_equiv` `p_sound`; defect = `1 - y` | 120 items, 40 tasks | None found; all 120 predictions load. |
| Exp79 secondary | Opus `M1_equiv` `p_sound`; defect = `1 - y` | 72 items, 24 tasks | Secondary only; preserves the previous zero-naive-exceedance counterexample check. |

Exp70 also retains its own source-experiment caveats, including the documented branch-literal overlap and unmet original cue-gate criterion. This worker does not edit or rerun Experiment 70.

## Metric definitions fixed before panel computation
For threshold `λ`, task `t`, and artifact loss `ℓ_ti(λ) ∈ [0,1]`, define `L_t(λ)` as the mean artifact loss within task `t`. Artifact loss is one exactly when the artifact is accepted (`score >= λ`) and defective.

1. **Population-risk miscoverage** is `Pr(R_pop(λ_hat) > α)`, where `R_pop(λ) = E[L_t(λ)]` over a declared task population. The secondary synthetic check uses a fixed finite population of 20,000 tasks and draws calibration tasks uniformly with replacement from that same population. Risk is then exact **for that declared finite population**, not an exact expectation over the continuous generator. The 1,000-draw rate remains a Monte Carlo estimate with uncertainty.
2. **Finite held-out exceedance** is `Pr(R_test(λ_hat) > α)` over random task-disjoint splits of a fixed finite panel, with `R_test` the unweighted mean of test-task losses. It does not verify the Learn-Then-Test population-risk guarantee.
3. **Selection rate** is the fraction of all 1,000 splits selecting any threshold.
4. **Exceedance rate** counts selected splits whose test-task mean loss exceeds alpha; non-selected splits contribute no exceedance and remain in the 1,000-split denominator. Conditional exceedance among selected splits is reported separately.
5. **Unconditional acceptance** is the mean of per-split artifact-acceptance fractions over all 1,000 splits and assigns **0** on non-selected splits.
6. **Conditional acceptance** is the mean of per-split artifact-acceptance fractions only over selected splits; if none select, it is `null`, not zero. Selected-split counts accompany every rate.

## Hypothesis decision rules fixed before panel computation
- **H83a original-literal:** `NOT EVALUABLE AS WRITTEN` because model/arm lanes are under-specified and Exp70 lacks one frozen prediction. For the prospective available-case criterion, each of the 12 `(benchmark, α)` pairs passes when clustered finite held-out exceedance is `<= δ + 0.02 = 0.07`; overall pass requires all 12. The Exp70 limitation remains attached to any overall verdict.
- **H83b original-literal:** `NOT EVALUABLE AS WRITTEN` because “on clustered panels” has no panel/alpha quantifier and lanes are under-specified. The prospective criterion requires **each of Experiments 50, 68, 70, and 81 to have naive finite held-out exceedance `> 0.05` for at least one alpha**. All 12 pair results and counterexamples remain visible; this is not a claim about the original wording's meaning.
- Exp79’s zero naive exceedance and every other zero or negative cell are preserved. Secondary panels do not enter the primary H83a/H83b denominators.

## Uncertainty and acceptance
For each binomial split rate `x/1000`, report a 95% Wilson score interval. Conditional rates use their selected-split denominator. For mean acceptance, report a two-sided 95% Student-t Monte Carlo interval across independent split draws using the sample standard deviation, clipped to `[0,1]`; if fewer than two selected splits exist, the interval is `null`. These intervals quantify split-draw uncertainty conditional on the fixed panel only. They do not cover task sampling, label error, missing predictions, model change, finite-population construction, or population generalization. The p-value’s exact small-sample enumeration is numerical evidence, not a proof.

## Deliverable and claim boundary
The correction must remove all writes outside this Experiment 83 folder, including `paper_latex/`. Complete `results/summary83.json`, saved split indices, exact commands, Lean build/axiom receipts and `NARROWED_CLAIM_RECORD_12-25-2026.md`, live `results.md`, `CKPT_exp83_risk.md`, and `qa/AGY_RESULTS_REQUEST.md` are required. Deterministic success does not imply H83a or H83b success, and no original-protocol or probability-proof closure will be claimed.
