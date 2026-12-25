# Experiment 83 Risk-Control Restoration Results

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/results.md>

**Status:** LANDED AS `dfa9e426`; POST-RUN AMENDMENT 03 SENSITIVITY WITH POST-REVIEW ERRATA; ORIGINAL PROTOCOL AND PROBABILITY PROOF NOT CLOSED; `agy` QA ACCEPT (1 MODEL, 1 STAGE); POST-QA DOC LANDED AS `abee95f9`
**Last updated:** 12-25-2026 17:12 CST
**Experiment:** `experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/`

## Live phase ledger

| Phase | State | Verified evidence |
|---|---|---|
| Input and base verification | DONE WITH PROVENANCE DISCREPANCY | Worker base `82ed00c5` verifies 6/6; correction parent `5af8e3f3` verifies 5/6 because external commit `30e2f1b3` changed `experiments/README.md`; all numerical panel sources match Amendment 02. See [provenance receipt](results/provenance83_amendment03.json) |
| Amendment 02 floor analysis | INVALID FOR GENERAL FRACTIONAL LOSSES | Exact independent counterexample gives rejection probability `0.07556639978421677` at nominal `0.05`; historical artifacts retained under `_floor_invalid` names |
| Amendment 03 correction protocol | DONE | Frozen at 16:20 CST before corrected benchmark execution; published ceiling formula, method-specific denominators, and post-run labels fixed |
| Post-review implementation erratum | DONE; POST-RUN | 16:44 addendum supersedes only the epsilon-shifted implementation, separates H83b pair records, and labels the historical QA REJECT; panels and splits are unchanged |
| Corrected deterministic benchmarks | DONE | 12,000 primary split evaluations per method plus separate secondary panels; splits byte-identical at `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501` |
| Hypothesis evaluation | DONE; LIMITED | Original-literal H83a/H83b not evaluable; post-run unconditional H83a PASS 12/12 and H83b FAIL 1/4; conditional and zero-selection diagnostics prevent a practical-benefit interpretation |
| Deterministic verification | DONE | 14/14 tests with zero skips, including execution-disabled historical-source regression; 450 binary and 7,920 fractional numerical cases; 36/36 audited cells and 36,000 split-method evaluations with zero mismatches; four artifacts byte-identical |
| Lean claim scope | DONE (NARROWED) | Lean 4.22.0 passed 5/5 deterministic declarations with expected axioms; no independence or probability bound proved |
| Independent correction re-review | DONE; NO CONCRETE BLOCKERS | Independent review resolved both reporting blockers and the ceiling caveat; the final binary worst-excess metadata clamp was corrected and retested; this is not `agy` light QA |
| Independent `agy` light QA | DONE; ACCEPT | Exactly `1 model, 1 stage` at reviewed main `21d526f`: zero critical/major findings and two non-blocking documentation notes; [public receipt](qa/AGY_RESULTS_12-25-2026.md) |
| Final public-scope checks | DONE | Coordinator validator passed 84/84 checks: receipt and source hashes, JSON, relative links, sensitive-pattern scan, canonical-panel equality, execution-disabled historical sources, and direct/staged whitespace checks |
| Landing | DONE | [dfa9e426](https://github.com/brando90/trustworthy-theorem-judges/commit/dfa9e4261b2d35985a58fe1b950dc3e34b36672b) pushed to `main`; `HEAD == origin/main`, clean tree, and all post-commit checks passed |

## Bottom line

- **Amendment 02 is invalid for general fractional bounded losses.** Its floor binomial tail is anti-conservative. The exact family in [hb_floor_counterexample83.json](results/hb_floor_counterexample83.json) rejects with probability `0.07556639978421677`, above both `0.05` and H83a's `0.07`. The invalid summary and report are preserved as [historical JSON](results/summary83_amendment02_floor_invalid.json) and a [warned historical report](results/generated_results83_amendment02_floor_invalid.md); their verdicts are not risk-control conclusions. The original executable sources are preserved privately; public `.py.txt` audit copies raise `EXECUTION DISABLED` before other imports or writes, and the 14-test suite verifies that execution leaves every result hash unchanged.
- **H83a:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; Amendment 03 post-run **unconditional PASS, 12/12 pairs**. This is abstention-adjusted, not selected-split risk control. **10/12 pairs have zero clustered selections and undefined conditional rates.** Exp50 at alpha 0.15 has unconditional `11/1000 = 0.0110` (Wilson 95% `[0.006153, 0.019589]`) with `120/1000` selections, but conditional `11/120 = 0.091667` (Wilson 95% `[0.051957, 0.156708]`), above `0.07`. Exp81 at alpha 0.15 has `0/1000` events and `1000/1000` selections. The unconditional pass therefore does not establish useful acceptance or conditional risk control.
- **H83b:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; Amendment 03 post-run **FAIL, 1/4 panels**. Exp50 naive unconditional rates are `0.1200`, `0.1430`, and `0.1970`; Exp68, Exp70, and Exp81 are zero at all tested alphas. The original quantifier remains under-specified. H83b now has 12 naive-specific diagnostic pair records (`3/12` above `0.05`, no generic `pass` field); they are not reused H83a verdicts or a 12-pair vote.
- **Formal and independence scope:** five deterministic Lean declarations only. No independence, p-value, population-risk bound, or finite-sample risk-control theorem was proved. The current post-review erratum uses literal unshifted `ceil(n * r_hat)` as in published LTT Proposition 1 Equation 6 for independent bounded losses; floating-point input remains an approximation, and real fixed-panel calibration samples without replacement, so task disjointness does not establish independence or population-risk control.
- **Exp70:** `63/64` items; missing `default_m1l__T3_state_interval_01_contains__A__S_B`. No score was imputed and original full-panel closure remains unresolved.

## Evidence map

- [Amendment 03 correction contract](AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md)
- [Independent `agy` ACCEPT receipt](qa/AGY_RESULTS_12-25-2026.md) — exactly `1 model, 1 stage`, with post-fix deterministic verification and both minor-note dispositions
- [Complete generated numerical report](results/generated_results83.md)
- [Complete machine-readable summary](results/summary83.json) — SHA-256 `bb54966293e730b3ef023dd21f396a851d260156f5ab710e83a274458c0440a6`
- [Saved splits](results/splits83.json) — SHA-256 `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`
- [Provenance and external-index drift receipt](results/provenance83_amendment03.json) — worker base `6/6`, parent `5/6`, numerical sources unchanged
- [Fractional-family numerical receipt](results/pvalue_fractional_check83.json) — `7,920/7,920`, zero failures; worst excess over delta `-0.0027182394694766415`; numerical evidence, not a proof
- [Independent audit](results/independent_audit83.json) and [reproduction receipt](results/reproduction83.json)
- [Historical Amendment 01 summary](results/summary83_amendment01_historical.json), byte-identical to its base artifact and not pooled with new panels

## Coordinator verification and reporting clarification

The coordinator independently reproduced the exact floor counterexample, froze Amendment 03 before corrected panel execution, and then ran the corrected runner, `14` tests, independent audit, reproduction driver, and direct Lean build. All `14` tests passed with zero skips; the binary `450` and fractional `7,920` enumerations passed; the audit covered `36/36` cells and `36,000` split-method evaluations with zero mismatches; and the four numerical artifacts reproduced byte-identically. The `7,920` cases and audit establish numerical consistency, not general validity or independence. Separately, the [provenance receipt](results/provenance83_amendment03.json) records worker-base `6/6` and parent `5/6` campaign hashes: external commit `30e2f1b3` changed only the index README, while every numerical real-panel source record and the finite-population construction remained identical between floor and ceiling runs. The external index and frozen manifest were not overwritten. The pre-review candidate passed `84/84` checks covering current receipt/source hashes, all 15 JSON files, 18 relative Markdown links, 36 public files, canonical-panel equality, active ceiling code, execution-disabled historical copies, and direct/staged whitespace checks. This is deterministic verification, not independent model QA.

A post-review erratum recorded at 16:44 CST supersedes only Amendment 03's epsilon-shifted implementation detail. A decisive in-memory test before the code change found that literal unshifted ceiling reproduced every saved panel exactly, passed all `450` binary and `7,920` fractional cases, and changed the reviewer boundary case from shifted `k=3`, `p=0.04778229776588165` to literal `k=4`, `p=0.0555111512312964 > 0.05`. The 16:42 CST run then preserved every panel, H83a pair, H83b panel record, completion flag, and split exactly; only H83b pair JSON and run metadata changed. H83b pair records are now naive-specific diagnostics, and `qa/results_qa_codex.txt` is prominently labeled HISTORICAL / SUPERSEDED. The current candidate passed `14/14` tests, independent H83b record audits, four-file reproduction, and `84/84` coordinator checks. Current summary SHA-256 is `bb54966293e730b3ef023dd21f396a851d260156f5ab710e83a274458c0440a6`; splits remain `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`.

Independent re-review subsequently resolved both reporting blockers and the ceiling-boundary caveat with no new concrete blocker. Its final metadata note found that binary `worst_excess_over_delta` had been initialized at zero; the test now starts at negative infinity and reports the observed maximum `-0.001022635770835903` (`n=29`, `alpha=0.15`, `delta=0.01`, rejection probability `0.008977364229164097`). The 14-test suite, independent audit, and reproduction still pass; panels, verdicts, summary, generated report, and splits are unchanged.

A reporting-only clarification added the machine-readable conditional-failure count and headline. Canonical panel objects were compared before and after and were exactly equal; splits also remained byte-identical. No metric, threshold, loader, or split changed during that clarification. Evaluation counts reuse each saved draw across three alphas and two methods: `12,000` and `36,000` are evaluation counts, not independent-observation counts.

## Unresolved Exp81 transient

A transient first Amendment 02 report showed Exp81 at alpha 0.15 with zero clustered selections. Both the current floor and corrected ceiling artifacts produce `1000/1000` selections with `0/1000` events, independently audited and byte-identical on rerun. The correction and reproduction do **not** identify the transient's root cause; a stale summary, different code/loader/version, or manual report state remains possible. This limitation stays open for independent QA rather than being silently discarded.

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

## Landing verification (12-25-2026 16:52 CST)

[dfa9e4261b2d35985a58fe1b950dc3e34b36672b](https://github.com/brando90/trustworthy-theorem-judges/commit/dfa9e4261b2d35985a58fe1b950dc3e34b36672b) is on `origin/main`. The committed tree was clean and `HEAD == origin/main` after fetch. Post-commit verification passed `14/14` tests, `36/36` cells and `36,000` evaluations plus H83b records, four-file byte-identical reproduction, direct Lean compilation with output exactly matching all five saved axiom lines, `84/84` coordinator checks, and blob-for-blob equality with the 35-file scanned candidate. Independent re-review found no concrete blocker. Original-protocol, independence, population-risk, and probability-proof closure remain unclaimed; `agy` light QA was still pending at that landing.

## Post-`agy` verification (12-25-2026 17:09 CST)

Independent Antigravity light QA returned **ACCEPT** at reviewed main `21d526fac47cbf43d79f5b2ac000b97e3827887d`, exactly **1 model, 1 stage**, with zero critical findings, zero major findings, and two non-blocking documentation notes. The [public QA receipt](qa/AGY_RESULTS_12-25-2026.md) records native model metadata and the separate-effort-field limitation. The section-cross-reference note is fixed in [Amendment 03 sections 9–10](AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md); the historical Amendment 02 report body remains byte-preserved for exact recoverability. No second model review was launched.

After that documentation-only fix, the coordinator reran the complete runner/test/audit/reproduction/Lean/manifest chain and the safe validator. Every command exited `0`, no file changed during the chain, and the validator passed `84/84` checks. Summary, splits, generated report, and run receipt hashes remain `bb549662…`, `dd37f0b8…`, `46f5daa1…`, and `a55764fb…`, respectively; full hashes are in the QA receipt. This post-fix deterministic verification is not a second independent model review and does not close any original scientific limitation.

The initial post-QA documentation commit is [abee95f9b6cfd9a1c19d1bc204533ddc62c0b296](https://github.com/brando90/trustworthy-theorem-judges/commit/abee95f9b6cfd9a1c19d1bc204533ddc62c0b296). This follow-up records that landing link; numerical artifacts are unchanged.

**TLDR-end:** [trustworthy-theorem-judges: Experiment 83 Amendment 03] Post-run ceiling-correction sensitivity is reported with conditional and unconditional denominators; Amendment 02 floor is invalid for general fractional losses, and original-protocol, independence, and probability-proof closure are not claimed. Landed as `dfa9e426`; independent `agy` light QA returned ACCEPT (`1 model, 1 stage`), post-fix deterministic verification passed with zero numerical drift, and QA documentation landed as `abee95f9`.
