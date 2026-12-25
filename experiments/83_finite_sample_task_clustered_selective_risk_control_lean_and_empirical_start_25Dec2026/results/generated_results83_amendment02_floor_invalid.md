> **INVALID FOR GENERAL FRACTIONAL BOUNDED LOSSES:** Amendment 03 found that the floor binomial tail is anti-conservative. This report is preserved only as historical evidence; its PASS/FAIL labels are not valid risk-control conclusions. See `AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md`.

# Experiment 83 Prospective Risk-Control Results (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/results/generated_results83.md>

**Generated:** 12-25-2026 15:53 CST
**Status:** PROSPECTIVE AVAILABLE-CASE RECORD; ORIGINAL PROTOCOL AND PROBABILITY PROOF NOT CLOSED

## Bottom line

- **H83a:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; prospective available-case **PASS** (12/12 pairs).
- **H83a selection diagnostic:** 10/12 pairs had zero clustered selections. The decision rule is unchanged; a pass dominated by abstention does not establish useful acceptance.
- **H83b:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; prospective available-case **FAIL** (1/4 panels).
- **Formal scope:** Lean 4.22.0 checked five deterministic declarations only. No independence, p-value, population-risk bound, or finite-sample risk-control theorem was proved.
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

Event rates use all 1,000 splits; non-selected splits are non-events. Acceptance is the mean of per-split artifact fractions. Unconditional acceptance assigns zero on non-selected splits; conditional acceptance uses only selected splits. Rate intervals are 95% Wilson intervals; acceptance intervals are 95% Student-t intervals across split draws, clipped to `[0,1]`.

| Panel | Metric | Alpha | Method | Event count/rate [95% CI] | Selected count/rate [95% CI] | Unconditional acceptance [95% CI] (n) | Conditional acceptance [95% CI] (n) |
|---|---|---:|---|---:|---:|---:|---:|
| `Exp50_Human449_Astra` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.05 | naive | 120/1000 = 0.1200 [0.1013, 0.1416] | 120/1000 = 0.1200 [0.1013, 0.1416] | 0.0714 [0.0593, 0.0835] (n=1000) | 0.5949 [0.5836, 0.6062] (n=120) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.10 | naive | 143/1000 = 0.1430 [0.1227, 0.1661] | 334/1000 = 0.3340 [0.3055, 0.3638] | 0.2001 [0.1823, 0.2179] (n=1000) | 0.5991 [0.5902, 0.6080] (n=334) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.15 | clustered | 42/1000 = 0.0420 [0.0312, 0.0563] | 257/1000 = 0.2570 [0.2309, 0.2850] | 0.1564 [0.1397, 0.1731] (n=1000) | 0.6086 [0.5992, 0.6180] (n=257) |
| `Exp50_Human449_Astra` | Held-out exceedance | 0.15 | naive | 197/1000 = 0.1970 [0.1735, 0.2228] | 837/1000 = 0.8370 [0.8128, 0.8586] | 0.5344 [0.5188, 0.5500] (n=1000) | 0.6385 [0.6319, 0.6450] (n=837) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5000 [0.5000, 0.5000] (n=1000) | 0.5000 [0.5000, 0.5000] (n=1000) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp68_DefaultM1L_Astra` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5000 [0.5000, 0.5000] (n=1000) | 0.5000 [0.5000, 0.5000] (n=1000) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5074 [0.5069, 0.5079] (n=1000) | 0.5074 [0.5069, 0.5079] (n=1000) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp70_DefaultM1L_Astra_AvailableCase` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.5074 [0.5069, 0.5079] (n=1000) | 0.5074 [0.5069, 0.5079] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |
| `Exp81_M1Equiv_Astra` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3333 [0.3333, 0.3333] (n=1000) | 0.3333 [0.3333, 0.3333] (n=1000) |

## Secondary counterexamples and population-risk distinction

Exp79 is a secondary fixed-panel counterexample check. The synthetic panel measures population-risk miscoverage exactly for its declared fixed finite population of 20,000 tasks; it is not exact for the continuous generator and is excluded from primary H83a/H83b.

| Panel | Metric | Alpha | Method | Event count/rate [95% CI] | Selected count/rate [95% CI] | Unconditional acceptance [95% CI] (n) | Conditional acceptance [95% CI] (n) |
|---|---|---:|---|---:|---:|---:|---:|
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.05 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.05 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.10 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.10 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.2892 [0.2866, 0.2918] (n=1000) | 0.2892 [0.2866, 0.2918] (n=1000) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.15 | clustered | 0/1000 = 0.0000 [0.0000, 0.0038] | 0/1000 = 0.0000 [0.0000, 0.0038] | 0.0000 [0.0000, 0.0000] (n=1000) | null (n=0) |
| `Exp79_VB256_M1equiv_Opus_Secondary` | Held-out exceedance | 0.15 | naive | 0/1000 = 0.0000 [0.0000, 0.0038] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.3157 [0.3128, 0.3187] (n=1000) | 0.3157 [0.3128, 0.3187] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.05 | clustered | 4/1000 = 0.0040 [0.0016, 0.0102] | 859/1000 = 0.8590 [0.8361, 0.8792] | 0.2119 [0.2036, 0.2201] (n=1000) | 0.2466 [0.2393, 0.2540] (n=859) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.05 | naive | 103/1000 = 0.1030 [0.0857, 0.1234] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.4268 [0.4193, 0.4343] (n=1000) | 0.4268 [0.4193, 0.4343] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.10 | clustered | 3/1000 = 0.0030 [0.0010, 0.0088] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.4796 [0.4722, 0.4871] (n=1000) | 0.4796 [0.4722, 0.4871] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.10 | naive | 67/1000 = 0.0670 [0.0531, 0.0842] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.6616 [0.6546, 0.6687] (n=1000) | 0.6616 [0.6546, 0.6687] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.15 | clustered | 9/1000 = 0.0090 [0.0047, 0.0170] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.6820 [0.6751, 0.6888] (n=1000) | 0.6820 [0.6751, 0.6888] (n=1000) |
| `FinitePopulation_Clustered_100x6_Secondary` | Population miscoverage | 0.15 | naive | 145/1000 = 0.1450 [0.1245, 0.1682] | 1000/1000 = 1.0000 [0.9962, 1.0000] | 0.8214 [0.8156, 0.8272] (n=1000) | 0.8214 [0.8156, 0.8272] (n=1000) |

## Hypothesis pair audit

| Panel | Alpha | Clustered count/rate | H83a pair `<=0.07` | Naive count/rate | Naive `>0.05` |
|---|---:|---:|---:|---:|---:|
| `Exp50_Human449_Astra` | 0.05 | 0/1000 = 0.0000 | True | 120/1000 = 0.1200 | True |
| `Exp50_Human449_Astra` | 0.10 | 0/1000 = 0.0000 | True | 143/1000 = 0.1430 | True |
| `Exp50_Human449_Astra` | 0.15 | 42/1000 = 0.0420 | True | 197/1000 = 0.1970 | True |
| `Exp68_DefaultM1L_Astra` | 0.05 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp68_DefaultM1L_Astra` | 0.10 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp68_DefaultM1L_Astra` | 0.15 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp70_DefaultM1L_Astra_AvailableCase` | 0.05 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp70_DefaultM1L_Astra_AvailableCase` | 0.10 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp70_DefaultM1L_Astra_AvailableCase` | 0.15 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp81_M1Equiv_Astra` | 0.05 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp81_M1Equiv_Astra` | 0.10 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |
| `Exp81_M1Equiv_Astra` | 0.15 | 0/1000 = 0.0000 | True | 0/1000 = 0.0000 | False |

## Limitations and claim boundary

- Original-literal H83a/H83b are not evaluable as written because lane choices are under-specified, H83b lacks a quantifier, and Exp70 has a missing frozen prediction. Prospective verdicts do not erase those limitations.
- Exp70 retains its source experiment's branch-literal overlap and unmet original cue-gate caveats. No Experiment 70 file was edited and no model was rerun.
- Intervals cover split-draw uncertainty conditional on each fixed panel only. They do not cover task sampling, label error, missing predictions, model change, finite-population construction, or population generalization.
- Exp79 and every zero/negative primary cell remain visible. Secondary panels do not enter primary hypothesis denominators.
- The Lean receipts in `results/lean_check83.json` and `results/lean_build83.txt` apply only to the five deterministic declarations listed in `NARROWED_CLAIM_RECORD_12-25-2026.md`.

## Reproduction

From this Experiment 83 folder, with CPU Python and the pinned Lean toolchain:

```bash
EXP83_RUN_TIMESTAMP='12-25-2026 15:53 CST' python3 scripts/run_exp83.py
python3 scripts/test_run_exp83.py
elan run leanprover/lean4:v4.22.0 lean lean/ClusteredRiskControl.lean
```

Numerical outputs are `results/summary83.json`, `results/splits83.json`, this generated report, and `results/run83_receipt.json`. The live root `results.md` and `CKPT_exp83_risk.md` carry phase and verification updates.

**TLDR-end:** [trustworthy-theorem-judges: Experiment 83 risk-control restoration] Prospective deterministic results are reported with denominators and uncertainty; original-protocol and probability-proof closure are not claimed.
