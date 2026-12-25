# Experiment 83 Post-Run HB Ceiling-Correction Sensitivity (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/results/generated_results83.md>

**Generated:** 12-25-2026 16:42 CST
**Status:** POST-RUN AMENDMENT_03 SENSITIVITY; AMENDMENT_02 FLOOR INVALID FOR GENERAL FRACTIONAL LOSSES; ORIGINAL PROTOCOL AND PROBABILITY PROOF NOT CLOSED

## Bottom line

- **Amendment 02 floor evidence:** invalid for general fractional bounded losses. See [the invalid historical report](generated_results83_amendment02_floor_invalid.md), [exact counterexample](hb_floor_counterexample83.json), and [Amendment 03](../AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md). Its PASS/FAIL labels are not risk-control conclusions.
- **H83a:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; post-run correction sensitivity **PASS** (12/12 pairs). The rule is unconditional and abstention-adjusted, not conditional selected-split risk control.
- **H83a selection diagnostic:** 10/12 pairs had zero clustered selections. Conditional rates are reported below; zero-selection conditionals are null, not measured passes.
- **Conditional H83a diagnostic:** 1 selected pair exceeds 0.07 (`Exp50_Human449_Astra` alpha=0.15: 11/120 = 0.091667). The unconditional verdict is not selected-split risk control; zero-selection pairs remain undefined.
- **H83b:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; post-run correction sensitivity **FAIL** (1/4 panels).
- **Formal scope:** Lean 4.22.0 checked five deterministic declarations only. No independence, p-value, population-risk bound, or finite-sample risk-control theorem was proved.
- **Independence scope:** the ceiling formula matches published LTT Proposition 1 Equation 6 for independent bounded losses. Real calibration tasks are sampled without replacement from fixed panels; task disjointness does not establish that assumption or population-risk control.
- **Exp70 limitation:** 63/64 frozen Astra `default_m1l` predictions are available; the missing cell is not imputed and original full-panel verdicts remain unresolved.

## Input denominators

| Panel | Role | Tasks | Items loaded / expected | Defective items | Missing predictions |
|---|---|---:|---:|---:|---|
| `Exp50_Human449_Astra` | primary | 50 / 50 | 175 / 175 | 52 | 0 |
| `Exp68_DefaultM1L_Astra` | primary | 24 / 24 | 96 / 96 | 48 | 0 |
| `Exp70_DefaultM1L_Astra_AvailableCase` | primary | 16 / 16 | 63 / 64 | 31 | 1 |
| `Exp81_M1Equiv_Astra` | primary | 40 / 40 | 120 / 120 | 80 | 0 |
| `Exp79_VB256_M1equiv_Opus_Secondary` | secondary | 24 / 24 | 72 / 72 | 48 | 0 |
| `FinitePopulation_Clustered_100x6_Secondary` | secondary | 100 calibration / 20000 population | 600 per draw | n/a | n/a (generated) |

## Primary finite held-out results

Unconditional event rates use all 1,000 splits; non-selected splits are non-events. Conditional event rates use selected splits only and are null at zero selections. Acceptance is the mean of per-split artifact fractions. Unconditional acceptance assigns zero on non-selected splits; conditional acceptance uses only selected splits. Rate intervals are 95% Wilson intervals; acceptance intervals are approximate 95% Student-t intervals across split draws, clipped to `[0,1]`. Evaluation counts reuse each draw across alphas and methods and are not independent-observation counts.

| Panel | Metric | Alpha | Method | Unconditional event [95% CI] | Conditional selected event [95% CI] | Selected count/rate [95% CI] | Unconditional acceptance [95% CI] (n) | Conditional acceptance [95% CI] (n) |
|---|---|---:|---|---:|---:|---:|---:|---:|
| `Exp50_Human449_Astra` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.05 | naive | 120/1000 = 0.1200 [0.1013, 0.1416] | 120/120 = 1.0000 [0.9690, 1.0000] | 120/1000 = 0.1200 [0.1013, 0.1416] | 0.0714 [0.0593, 0.0835] (n=1000) | 0.5949 [0.5836, 0.6062] (n=120) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.10 | naive | 143/1000 = 0.1430 [0.1227, 0.1661] | 143/334 = 0.4281 [0.3762, 0.4817] | 334/1000 = 0.3340 [0.3055, 0.3638] | 0.2001 [0.1823, 0.2179] (n=1000) | 0.5991 [0.5902, 0.6080] (n=334) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.15 | clustered | 11/1000 = 0.0110 [0.0062, 0.0196] | 11/120 = 0.0917 [0.0520, 0.1567] | 120/1000 = 0.1200 [0.1013, 0.1416] | 0.0714 [0.0593, 0.0835] (n=1000) | 0.5949 [0.5836, 0.6062] (n=120) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.15 | naive | 197/1000 = 0.1970 [0.1735, 0.2228] | 197/837 = 0.2354 [0.2079, 0.2653] | 837/1000 = 0.8370 [0.8128, 0.8586] | 0.5344 [0.5188, 0.5500] (n=1000) | 0.6385 [0.6319, 0.6450] (n=837) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5000 [0.5000, 0.5000] (n=1000) | 0.5000 [0.5000, 0.5000] (n=1000) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5000 [0.5000, 0.5000] (n=1000) | 0.5000 [0.5000, 0.5000] (n=1000) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5074 [0.5069, 0.5079] (n=1000) | 0.5074 [0.5069, 0.5079] (n=1000) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5074 [0.5069, 0.5079] (n=1000) | 0.5074 [0.5069, 0.5079] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |

## Secondary counterexamples and population-risk distinction

Exp79 is a secondary fixed-panel counterexample check. The synthetic panel measures population-risk miscoverage exactly for its declared fixed finite population of 20,000 tasks; it is not exact for the continuous generator and is excluded from primary H83a/H83b. Synthetic acceptance is full-finite-population acceptance at the selected threshold, not held-out test-artifact acceptance.

| Panel | Metric | Alpha | Method | Unconditional event [95% CI] | Conditional selected event [95% CI] | Selected count/rate [95% CI] | Unconditional acceptance [95% CI] (n) | Conditional acceptance [95% CI] (n) |
|---|---|---:|---|---:|---:|---:|---:|---:|
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.2892 [0.2866, 0.2918] (n=1000) | 0.2892 [0.2866, 0.2918] (n=1000) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | null (0/0) | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3157 [0.3128, 0.3187] (n=1000) | 0.3157 [0.3128, 0.3187] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.05 | clustered | 3/1000 = 0.0030 [0.0010, 0.0088] | 3/826 = 0.0036 [0.0012, 0.0106] | 826/1000 = 0.8260 [0.8013, 0.8482] | 0.1968 [0.1886, 0.2050] (n=1000) | 0.2383 [0.2311, 0.2455] (n=826) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.05 | naive | 103/1000 = 0.1030 [0.0857, 0.1234] | 103/1000 = 0.1030 [0.0857, 0.1234] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.4268 [0.4193, 0.4343] (n=1000) | 0.4268 [0.4193, 0.4343] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.10 | clustered | 1/1000 = 0.0010 [0.0002, 0.0056] | 1/1000 = 0.0010 [0.0002, 0.0056] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.4595 [0.4519, 0.4670] (n=1000) | 0.4595 [0.4519, 0.4670] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.10 | naive | 67/1000 = 0.0670 [0.0531, 0.0842] | 67/1000 = 0.0670 [0.0531, 0.0842] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.6616 [0.6546, 0.6687] (n=1000) | 0.6616 [0.6546, 0.6687] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.15 | clustered | 7/1000 = 0.0070 [0.0034, 0.0144] | 7/1000 = 0.0070 [0.0034, 0.0144] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.6471 [0.6401, 0.6541] (n=1000) | 0.6471 [0.6401, 0.6541] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.15 | naive | 145/1000 = 0.1450 [0.1245, 0.1682] | 145/1000 = 0.1450 [0.1245, 0.1682] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.8214 [0.8156, 0.8272] (n=1000) | 0.8214 [0.8156, 0.8272] (n=1000) |

## Hypothesis pair audit

| Panel | Alpha | Clustered unconditional | Clustered conditional | H83a `<=0.07` | Naive unconditional | Naive conditional | Naive `>0.05` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Exp50_Human449_Astra` | 0.05 | 0/1000 = 0.0000 | null | True | 120/1000 = 0.1200 | 1.0000 (n=120) | True |
| `Exp50_Human449_Astra` | 0.10 | 0/1000 = 0.0000 | null | True | 143/1000 = 0.1430 | 0.4281 (n=334) | True |
| `Exp50_Human449_Astra` | 0.15 | 11/1000 = 0.0110 | 0.0917 (n=120) | True | 197/1000 = 0.1970 | 0.2354 (n=837) | True |
| `Exp68_DefaultM1L_Astra` | 0.05 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | null | False |
| `Exp68_DefaultM1L_Astra` | 0.10 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |
| `Exp68_DefaultM1L_Astra` | 0.15 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |
| `Exp70_DefaultM1L_Astra_AvailableCase` | 0.05 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | null | False |
| `Exp70_DefaultM1L_Astra_AvailableCase` | 0.10 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |
| `Exp70_DefaultM1L_Astra_AvailableCase` | 0.15 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |
| `Exp81_M1Equiv_Astra` | 0.05 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |
| `Exp81_M1Equiv_Astra` | 0.10 | 0/1000 = 0.0000 | null | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |
| `Exp81_M1Equiv_Astra` | 0.15 | 0/1000 = 0.0000 | 0.0000 (n=1000) | True | 0/1000 = 0.0000 | 0.0000 (n=1000) | False |

## Limitations and claim boundary

- Original-literal H83a/H83b are not evaluable as written because lane choices are under-specified, H83b lacks a quantifier, and Exp70 has a missing frozen prediction. Post-run sensitivity verdicts do not erase those limitations.
- Amendment 02 used floor and is invalid for general fractional bounded losses. Amendment 03 uses the published ceiling formula, but numerical enumeration and deterministic reproduction are not a general proof.
- Real fixed-panel calibration uses sampling without replacement. Independent bounded losses required by the HB p-value are not established; finite held-out exceedance is not population-risk miscoverage.
- Exp70 retains its source experiment's branch-literal overlap and unmet original cue-gate caveats. No Experiment 70 file was edited and no model was rerun.
- Intervals cover split-draw uncertainty conditional on each fixed panel only. They are per-cell, not simultaneous, and do not cover task sampling, label error, missing predictions, model change, finite-population construction, or population generalization. Student-t intervals are approximate for bounded zero-inflated outcomes; zero-width intervals are not certainty.
- Exp79 and every zero/negative primary cell remain visible. Secondary panels do not enter primary hypothesis denominators.
- The Lean receipts in `results/lean_check83.json` and `results/lean_build83.txt` apply only to the five deterministic declarations listed in `NARROWED_CLAIM_RECORD_12-25-2026.md`.

## Reproduction

From this Experiment 83 folder, with CPU Python and the pinned Lean toolchain:

```bash
EXP83_RUN_TIMESTAMP='12-25-2026 16:42 CST' python3 scripts/run_exp83.py
python3 scripts/test_run_exp83.py
python3 scripts/audit_exp83.py
python3 scripts/reproduce_exp83.py
elan run leanprover/lean4:v4.22.0 lean lean/ClusteredRiskControl.lean
```

Numerical outputs are `results/summary83.json`, `results/splits83.json`, this generated report, and `results/run83_receipt.json`. The live root `results.md` and `CKPT_exp83_risk.md` carry phase and verification updates. Reproduction establishes determinism, not mathematical validity or the cause of the disclosed Exp81 transient.

**TLDR-end:** [trustworthy-theorem-judges: Experiment 83 Amendment 03] Post-run ceiling-correction sensitivity is reported with conditional and unconditional denominators; Amendment 02 floor is invalid for general fractional losses, and original-protocol, independence, and probability-proof closure are not claimed.
