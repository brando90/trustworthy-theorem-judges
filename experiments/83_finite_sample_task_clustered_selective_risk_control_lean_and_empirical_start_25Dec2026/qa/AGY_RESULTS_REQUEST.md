# Experiment 83 Independent `agy` Results-QA Request (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/qa/AGY_RESULTS_REQUEST.md>

**Date:** 12-25-2026 16:48 CST
**Status:** COMPLETE — **ACCEPT**, exactly **1 model, 1 stage**; see [AGY_RESULTS_12-25-2026.md](AGY_RESULTS_12-25-2026.md)
**Requested tier:** light QA, **1 model, 1 stage**
**Requested reviewer route:** existing `agy` 1.6.4, `gemini-4-carbon-high`, effort `high`

## Request

Review the corrected Experiment 83 post-run Amendment 03 sensitivity and the preserved Amendment 02 failure for scientific and deterministic correctness. Do not rerun models, open sealed Wave-2 data, edit another experiment, push, or contact anyone. Return `ACCEPT`, `ACCEPT-WITH-FIXES`, or `REJECT`, with critical/major/minor findings tied to exact files and lines and with deterministic reproduction steps. A separate read-only correction review is not a substitute for this requested tier.

## Inputs to review

- `PREREG.md`, `AMENDMENT_01.md`, `AMENDMENT_02_PROTOCOL_RESTORATION_12-25-2026.md`, and `AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md`, especially section 9 post-review erratum.
- `qa/results_qa_codex.txt` only as a prominently labeled HISTORICAL / SUPERSEDED Amendment 02 receipt, not current acceptance evidence.
- `scripts/run_exp83.py`, `scripts/test_run_exp83.py`, `scripts/audit_exp83.py`, and `scripts/reproduce_exp83.py`.
- Invalid historical evidence: execution-disabled `scripts/run_exp83_amendment02_floor_invalid.py.txt` and `scripts/test_run_exp83_amendment02_floor_invalid.py.txt`, plus `results/summary83_amendment02_floor_invalid.json`, `results/generated_results83_amendment02_floor_invalid.md`, and `results/pvalue_check83_amendment02_floor_binary_only.json`.
- `results/summary83.json`, `results/splits83.json`, `results/generated_results83.md`, `results/hb_floor_counterexample83.json`, `results/pvalue_check83.json`, `results/pvalue_fractional_check83.json`, `results/independent_audit83.json`, `results/reproduction83.json`, `results/run83_receipt.json`, `results/provenance83_amendment03.json`, and root `results.md`.
- `lean/ClusteredRiskControl.lean`, `lean/lean-toolchain`, `results/lean_check83.json`, `results/lean_build83.txt`, `results/lean_receipt_sha256.txt`, and `NARROWED_CLAIM_RECORD_12-25-2026.md`.
- `CKPT_exp83_risk.md` for launch history, limitations, and the unresolved transient note.

## Deterministic evidence already observed

- Correction parent `5af8e3f3b65fd0bb23406bed60d81965163d2eea`; prior worker base `82ed00c5ff4087557fb887746c9f0e4d2846459c`. Worker base verifies `6/6` declared campaign hashes; parent verifies `5/6` because external commit `30e2f1b3` changed `experiments/README.md`. Every numerical real-panel source and the finite-population construction matches Amendment 02; see `results/provenance83_amendment03.json`. The external index and frozen manifest were not overwritten.
- Amendment 03 was frozen at 16:20 CST before corrected benchmark execution. The original corrected run was 16:22 CST; the post-review erratum run is 16:42 CST and the erratum was recorded at 16:44 CST. All are post-run sensitivity, not prospective or original-protocol closure.
- Final summary SHA-256: `bb54966293e730b3ef023dd21f396a851d260156f5ab710e83a274458c0440a6`. Saved splits are unchanged at `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`.
- Tests: `14/14` passed with zero skips. Exact binary boundary enumeration: `450/450`, zero failures; observed worst excess over delta `-0.001022635770835903` at `n=29`, `alpha=0.15`, `delta=0.01`, rejection probability `0.008977364229164097`. Exact two-point fractional families: `7,920/7,920`, zero failures; worst excess over delta `-0.0027182394694766415`. The fourteenth test executes both invalid historical `.py.txt` copies, verifies explicit `EXECUTION DISABLED` failure, and confirms every result hash remains unchanged.
- Post-review errata: literal unshifted `ceil(n * r_hat)`; reviewer boundary case `k=4`, `p=0.0555111512312964 > 0.05` rather than shifted `k=3`, `p=0.04778229776588165`. Every saved panel matched exactly in the decisive pre-change test. H83b now has 12 naive-specific pair records with no generic `pass`, `3/12` above `0.05`, and an explicit not-a-12-pair-vote scope. The old Codex REJECT is labeled HISTORICAL / SUPERSEDED.
- Independent recomputation: `36/36` method-alpha cells and `36,000` split-method evaluations plus 12 H83b pair records and four panel records, zero mismatches. There are `6,000` underlying saved random draws; evaluations reuse draws across three alphas and two methods and are not independent-observation counts.
- Reproduction: summary, splits, generated report, and run receipt are byte-identical on rerun. Canonical panel objects were also exactly unchanged by the later reporting-only clarification.
- Lean 4.22.0: `5/5` deterministic declarations passed. Three channel lemmas use no axioms; the other two use only `propext` and `Quot.sound`. No probability theorem was formalized.

## Exact corrected outcomes to check

- Amendment 02 floor counterexample: independent losses `{0,0.95}`, `n=25`, `alpha=0.15`, mean `0.151`; floor rejection probability `0.07556639978421677`, above `0.05` and `0.07`. Ceiling rejection probability in the same family is `0.013200164719630345`. The published LTT Proposition 1 Equation 6 uses `ceil(n*R_hat)`: <https://arxiv.org/html/2110.01052v3>.
- Original-literal H83a/H83b: `NOT_EVALUABLE_AS_WRITTEN`.
- Post-run H83a: unconditional PASS `12/12`, but `10/12` pairs have zero clustered selections. Exp50 alpha `0.15`: unconditional `11/1000 = 0.0110`, Wilson 95% `[0.006153, 0.019589]`, selection `120/1000`; conditional `11/120 = 0.091667`, Wilson 95% `[0.051957, 0.156708]`, above `0.07`. Exp81 alpha `0.15`: `0/1000` events with `1000/1000` selections. The summary records one selected pair above the conditional `0.07` threshold.
- Post-run H83b: FAIL `1/4` panels. Exp50 naive unconditional rates are `0.1200`, `0.1430`, and `0.1970`; Exp68/70/81 are zero at all tested alphas. Its 12 naive-specific diagnostic pair records have `3/12` above `0.05` and are not reused H83a verdicts or a 12-pair vote.
- Secondary finite population: clustered miscoverage `0.0030`, `0.0010`, and `0.0070` at alphas `0.05`, `0.10`, and `0.15`; naive rates `0.1030`, `0.0670`, and `0.1450`. Risk is exact only for the declared fixed 20,000-task population, not the continuous generator.
- Exp70 remains `63/64` items with exactly `default_m1l__T3_state_interval_01_contains__A__S_B` missing. No score was imputed.

## Required review questions

1. **Floor defect and ceiling correction:** Is the exact counterexample correctly computed and encoded? Does the active runner and independent audit implement the published ceiling rule, with floor retained only in explicitly invalid historical artifacts and the counterexample test helper?
2. **Timing and labels:** Are Amendment 02 and Amendment 03 clearly distinguished as invalid history versus post-run correction sensitivity? Is any wording still improperly calling the new run prospective, original-protocol closure, or a proved theorem?
3. **Denominators:** Are clustered and naive rates computed with their own `executed_splits`? Are `clustered_denominator` and `naive_denominator` correct in every pair and report?
4. **Split integrity and independence:** Are saved task-disjoint splits, seeds, and hashes correct? Does the report avoid treating task disjointness or sampling without replacement as proof of independent bounded losses?
5. **Event and acceptance denominators:** Are unconditional and conditional event rates, selection rates, unconditional acceptance, and conditional acceptance correctly distinguished? Are zero-selection conditionals `null`, not zero or measured passes?
6. **Numerical evidence scope:** Do the `450` binary and `7,920` fractional enumerations support only their stated numerical scope? Does any text overclaim general bounded-loss validity or real-panel independence from them?
7. **Hypotheses and counterexamples:** Are the exact H83a/H83b outcomes and all zero/negative cells preserved? Is the unconditional H83a PASS explicitly prevented from being read as selected-split or practical risk-control benefit, especially given Exp50's conditional `0.091667`?
8. **Population versus held-out events and count scope:** Are finite held-out exceedance and fixed-finite-population miscoverage distinct? Are synthetic acceptance and the `6,000` draws versus `36,000` evaluations described correctly?
9. **Uncertainty:** Are Wilson and Student-t calculations consistent with the saved rounded summaries? Are per-cell, approximate, zero-width, and non-simultaneous interval limitations explicit?
10. **Lean scope:** Do comments, scripts, reports, and historical warnings claim only the five exact deterministic statements and never a Lean-proved probability bound?
11. **Transient report discrepancy:** An initial Amendment 02 report showed Exp81 alpha `0.15` with zero clustered selections; current floor and ceiling artifacts produce `1000/1000`. The root cause remains unidentified. Is the disclosure sufficient, and what further deterministic evidence would be useful without hiding the uncertainty?
12. **Scope and privacy:** Do outputs stay inside Experiment 83 and avoid credentials, sealed data, rater-level rows, local absolute paths, private session identifiers, forbidden `paper_latex/` writes, and edits to other owners' files? Are invalid historical files unmistakably labeled?

## Result and coordinator close-out

The existing approved `agy` light-QA route returned **ACCEPT** at reviewed main `21d526fac47cbf43d79f5b2ac000b97e3827887d`, exactly **1 model, 1 stage**, with zero critical/major findings and two non-blocking documentation notes. The verified cross-reference fix was applied, the historical report was preserved, and the complete deterministic chain passed with zero file drift. See [AGY_RESULTS_12-25-2026.md](AGY_RESULTS_12-25-2026.md). No second model review was launched. Do not convert an unconditional or abstention-heavy numerical result into a submission or award-readiness claim.
