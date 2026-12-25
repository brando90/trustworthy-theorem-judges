# Experiment 83 Amendment 03 — Post-Run Hoeffding–Bentkus Ceiling Correction (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md>

**Date:** 12-25-2026 16:20 CST (America/Chicago)
**Status:** **POST-RUN CORRECTION / SENSITIVITY ONLY**, frozen before any corrected benchmark panel is executed
**Original protocol and probability-proof closure:** **NOT CLAIMED**

## 1. Timing and preserved evidence

Amendment 02's floor-based panel outcomes have been observed and independently reproduced. Independent review then identified a fractional-loss counterexample to its binomial-tail rounding rule. The coordinator reproduced that counterexample exactly before writing this amendment.

This amendment is therefore **not prospective** and must not be described as outcome-blind restoration of the original preregistration. It defines a post-run correction and sensitivity analysis. Amendment 02, the original preregistration, Amendment 01, all frozen inputs, and all negative results remain preserved.

The invalid Amendment 02 artifacts are retained under explicit `_floor_invalid` names, including:

- `results/summary83_amendment02_floor_invalid.json` — SHA-256 `09ccff3b32ad4667627de2c3074bae84705b80247892afb814d0e1e564774389` before this correction;
- `results/generated_results83_amendment02_floor_invalid.md`, with an invalidity warning above the unchanged numerical tables;
- `results/run83_receipt_amendment02_floor_invalid.json`;
- `results/pvalue_check83_amendment02_floor_binary_only.json`;
- `scripts/run_exp83_amendment02_floor_invalid.py.txt` and `scripts/test_run_exp83_amendment02_floor_invalid.py.txt` as execution-disabled audit copies, not for new claims.

The saved splits are unchanged by this correction and must remain byte-identical with SHA-256 `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`. Evaluation counts reuse each draw across three alpha values and two methods; they are not counts of independent observations.

## 2. Decisive defect

Amendment 02 used `floor(n * r_hat)` in the Bentkus binomial CDF and called it conservative for fractional task-average losses. That claim is false.

The exact receipt `results/hb_floor_counterexample83.json` uses independent task losses in `{0, 0.95}`, `n=25`, `alpha=0.15`, `delta=0.05`, and population mean `0.151 > alpha`. The high-loss probability is exactly `151/950`.

- Floor rejects for `K in {0,1}` with exact rejection probability `0.07556639978421677`, exceeding both `delta=0.05` and H83a's `0.07` tolerance.
- Ceiling rejects only for `K=0` in the same family, with numerical rejection probability `0.013200164719630345`.

This is a valid counterexample to the floor implementation's general bounded-loss interpretation. It is not a recomputation of the saved Exp50 count and not a Lean proof.

The published Learn-then-Test formula uses the ceiling: Angelopoulos et al., *Learn then Test: Calibrating Predictive Algorithms to Achieve Risk Control*, Proposition 1, Equation 6, `e * Pr(Bin(n, alpha) <= ceil(n * R_hat))`: <https://arxiv.org/html/2110.01052v3>. The older Experiment 83 runner also used ceiling before Amendment 02 changed it to floor.

## 3. Frozen correction contract

Before corrected benchmark execution, the following choices are fixed:

1. **P-value:** use `ceil(n * r_hat - 1e-12)` only to prevent floating-point overshoot at integer boundaries, clipped to `[0,n]`. The substantive rounding rule is the published `ceil(n * r_hat)`. Keep the hybrid minimum with the Hoeffding KL term. Document that validity requires independent bounded losses; no independence proof for the fixed real panels is supplied.
2. **Denominators:** compute clustered rates with `clustered.executed_splits` and naive rates with `naive.executed_splits`. Record `clustered_denominator` and `naive_denominator` separately in every pair. Do not reuse the clustered denominator for naive rates.
3. **Unchanged empirical protocol:** retain the frozen loaders, model/arm lanes, missing-cell handling, seeds, 1,000 splits per panel, alpha grid `{0.05,0.10,0.15}`, delta `0.05`, lambda grid, task-disjoint permutations, threshold traversal, and finite-population construction. Exp70 remains `63/64` with exactly `default_m1l__T3_state_interval_01_contains__A__S_B` missing; no imputation or model call is allowed.
4. **Unchanged numerical hypothesis thresholds:** H83a still uses unconditional clustered held-out exceedance `<=0.07` over all 1,000 splits for each of 12 pairs; H83b still requires each of four panels to have naive exceedance `>0.05` at at least one alpha. These are Amendment 02 operationalizations, not recovered original wording.
5. **Verdict names:** new outcomes are labeled `post_run_correction_sensitivity_verdict`, never original-protocol closure and never a new prospective preregistration. Original-literal H83a/H83b remain `NOT_EVALUABLE_AS_WRITTEN`.
6. **Selection reporting:** report unconditional and conditional selected-split event rates side by side. Non-selected splits remain non-events in the unconditional denominator; zero-selection conditional rates are `null`, not measured passes. No abstention-heavy result may be called practical risk-control benefit.
7. **Claim boundary:** finite held-out exceedance remains distinct from population-risk miscoverage. Synthetic risk is exact only for the declared fixed 20,000-task population. Real calibration tasks are sampled without replacement from fixed panels, so task disjointness alone does not establish the independent-loss assumption. Lean still proves only five deterministic declarations.

## 4. Required numerical evidence before acceptance

The corrected test suite must include:

- the original `450` exact binary-boundary cases;
- `7,920` exact two-point fractional-family cases with `n=1..30`, alpha `{0.05,0.10,0.15,0.25,0.50}`, high loss `{0.25,0.50,0.75,0.95,1.0}` when above alpha, mean fraction `{0.01,0.10,0.50,0.90}` between alpha and high loss, and delta `{0.01,0.05,0.10}`;
- the exact floor counterexample above, which must fail if the runner reverts to floor;
- a method-specific denominator regression test with different clustered and naive denominators;
- saved-split, denominator, hypothesis-scope, Wilson, and acceptance-interval consistency checks.

A standalone pre-amendment run of the `7,920` fractional cases produced zero violations; the worst excess over delta was `-0.0027182394694766415`. This is numerical evidence only, not a proof for arbitrary bounded losses or dependent fixed-panel samples. The integrated test receipt must reproduce the count and outcomes independently.

The independent audit must use the ceiling formula, compare event/selection/conditional rates and acceptance means, and state that shared loaders, independence, and mathematical validity are not proved. Byte-identical reproduction establishes determinism only.

## 5. Acceptance and reporting boundary

Acceptance requires all corrected tests and the independent audit to pass, unchanged split hashes, complete `12,000` primary split evaluations per method, separate secondary counts, exact missingness, valid internal receipt hashes, and byte-identical numerical reproduction. Any failure blocks landing.

The live report must link the invalid floor evidence and this amendment, give exact new denominators and uncertainty, preserve all zero/negative cells, and state the unresolved Exp81 transient separately. Deterministic agreement does not resolve that transient's root cause.

No corrected result may be used to claim that the original preregistered theorem was proved, that real-panel population risk is controlled, that the Exp70 full panel is closed, or that the paper is submission-ready. Independent `agy` light QA remains required after deterministic integration.

## 6. Post-outcome reporting clarification (12-25-2026 16:26 CST)

After the corrected outcomes were observed, the report was strengthened to make the selected-split result explicit. Exp50 at alpha `0.15` has unconditional `11/1000 = 0.0110` (Wilson 95% `[0.006153, 0.019589]`) with `120/1000` selections, but conditional `11/120 = 0.091667` (Wilson 95% `[0.051957, 0.156708]`), above `0.07`. Exp81 at alpha `0.15` has `0/1000` events with `1000/1000` selections; the other `10/12` primary pairs have zero selections and undefined conditional rates.

The summary now records `pairs_with_selection_and_conditional_rate_above_0_07 = 1`, and the generated headline states the conditional failure directly. Canonical panel objects were exactly equal before and after this reporting-only clarification, and splits remained byte-identical. No p-value, threshold, loader, metric, or split changed. Final summary SHA-256 is `5642af14199bd0f74f73c97bfa26696a6fa94861ebbe5b91589f2238afbc179d`; split SHA-256 remains `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`. The unconditional H83a PASS must not be cited as selected-split or practical risk-control evidence.

## 7. Provenance discrepancy recorded after parent rebase (12-25-2026 16:26 CST)

The prior worker worktree at `82ed00c5ff4087557fb887746c9f0e4d2846459c` reverified all `6/6` declared campaign input hashes. The correction parent at `5af8e3f3b65fd0bb23406bed60d81965163d2eea` verifies `5/6`: external commit `30e2f1b3b094e3e08200414197efdf71acc826b1` changed `experiments/README.md` after the worker base. Expected README SHA-256 is `78bd33d90abd88de799c5849ad7407ebe491ff8fab1a6cafeb75fee8732d4ff3`; parent SHA-256 is `f90520ec0d55570f8952d5a52cb0245de83605e2fadc038728a8907722b90733`.

This is an external index/provenance discrepancy, not a silently accepted numerical-input change. Every real-panel source record is exactly equal between the invalid Amendment 02 summary and corrected Amendment 03 summary, and the finite-population hash is also unchanged. The external index and frozen hash manifest were preserved without overwrite. Full machine-readable evidence is `results/provenance83_amendment03.json`.

## 8. Execution-safety clarification (12-25-2026 16:38 CST)

A staged-candidate audit found that the preserved Amendment 02 Python sources still contained their original active output paths. Executing them could therefore overwrite corrected artifacts. The exact original executable sources were preserved privately with SHA-256 `a338c6daaa9557aa88dfc6e8f2d716e03908253656584d45d7da0e6f05fb0640` (runner) and `87cb584539586b7d9aae5ddd6fd5dadeafb6058257379a436a27b45be17f7ca6` (tests).

The public copies are now `scripts/run_exp83_amendment02_floor_invalid.py.txt` and `scripts/test_run_exp83_amendment02_floor_invalid.py.txt`. Each raises `EXECUTION DISABLED` immediately after `from __future__ import annotations` and before any other import or write. This placement avoids a future-import SyntaxError and makes the intended failure explicit. The fourteenth active regression test executes both copies, checks that failure, and verifies every file in `results/` remains hash-identical. The suite passes `14/14`; independent audit and reproduction still pass. No panel, split, hypothesis, or numerical receipt changed: summary SHA-256 remains `5642af14199bd0f74f73c97bfa26696a6fa94861ebbe5b91589f2238afbc179d` and splits remain `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`.

## 9. Post-review implementation erratum (12-25-2026 16:44 CST)

This section is a **post-run erratum**, not prospective protocol and not original-protocol closure. It supersedes only section 3 item 1's instruction to subtract `1e-12` before ceiling; section 4 specifies the required numerical tests. The frozen earlier text and hashes remain unchanged for provenance.

Independent review found that the shift could round a legitimate value just above an integer down to that integer. Before editing code, a decisive in-memory test evaluated literal `ceil(n * r_hat)` over the existing `450` binary and `7,920` fractional families and every saved 1,000-draw panel. It found zero panel differences, zero enumeration failures, and the reviewer case `n=15`, `alpha=0.5`, `r_hat=(3+5e-13)/15` changed from shifted `k=3`, `p=0.04778229776588165` (reject at `0.05`) to literal `k=4`, `p=0.0555111512312964` (do not reject). Private decisive receipt SHA-256 is `c180fd2e2af9afcbbdc3f9cd1ec89dfd16b124a249bc640abe9251bdbad3e90a`. Floating-point input remains a numerical approximation; this is numerical evidence, not a general proof.

The same review found that H83b reused H83a pair records. H83b now has separate naive-specific diagnostic records with threshold `0.05`, criterion `unconditional naive held-out exceedance > 0.05`, and `naive_above_delta`, with no generic `pass`. Exactly `3/12` records are above delta. `pair_results_scope` states that these are diagnostics, not a 12-pair vote; the panel-level any-alpha verdict remains FAIL `1/4`. The independent audit now recomputes these 12 pair records, four panel records, and the verdict. `qa/results_qa_codex.txt` is prominently labeled HISTORICAL / SUPERSEDED for Amendment 02 base `82ed00c5` only and does not satisfy pending `agy` QA.

The post-erratum run timestamp is `12-25-2026 16:42 CST`. Every canonical panel, H83a pair, H83b panel record, completion flag, and split is exactly unchanged from the pre-review candidate. The generated report changed only its header timestamp and reproduction-command timestamp. Current summary SHA-256 is `bb54966293e730b3ef023dd21f396a851d260156f5ab710e83a274458c0440a6` (previously `5642af14199bd0f74f73c97bfa26696a6fa94861ebbe5b91589f2238afbc179d`); generated report SHA-256 is `46f5daa1f806c7b8af4091c2931c7c08a419200422a02d2f0234fac643b06815` (previously `718481e43a35b45eae424b5c83f21ffc03bf6867fe1e78b24e2496710a885807`); splits remain `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`. Verification passes `14/14` tests, `36/36` cells and `36,000` evaluations plus H83b records, four-file byte-identical reproduction, and `84/84` coordinator checks. Independent re-review resolved the prior blockers with no new concrete blocker; landing and `agy` light QA remain pending.

Final metadata follow-up (12-25-2026 16:48 CST): independent re-review found no new concrete blocker and noted a non-blocking binary metadata clamp. `worst_excess` now initializes at negative infinity rather than zero, so `results/pvalue_check83.json` reports the observed maximum `-0.001022635770835903` at `n=29`, `alpha=0.15`, `delta=0.01`, rejection probability `0.008977364229164097`, instead of `0.0`. The regression asserts this value. Tests `14/14`, independent audit, and reproduction pass again; no panel, verdict, summary, generated report, or split changed.

## 10. Post-`agy` documentation erratum (12-25-2026)

Independent Antigravity light QA at reviewed main `21d526fac47cbf43d79f5b2ac000b97e3827887d` returned **ACCEPT**, exactly **1 model, 1 stage**, with zero critical findings, zero major findings, and two non-blocking documentation notes. The first note identified the section-reference error corrected in section 9 above: the shifted-ceiling instruction is in section 3 item 1, while section 4 specifies the required tests. This section records that post-review documentation correction; no runner, audit, panel, split, hypothesis, or numerical receipt changed.

The second note concerns the original `Doc link` retained below the invalidity banner in `results/generated_results83_amendment02_floor_invalid.md`. That historical body is intentionally preserved so removing the two warning lines recovers the original report SHA-256 `42ebec8a08f6e3d1ef2abb1cec5c23460bb9d8047e284023ae86ff543ab17cb1`; it is not edited.

Post-fix deterministic outcomes and the sanitized public review receipt are recorded in `qa/AGY_RESULTS_12-25-2026.md`. No second model review was launched. Original-protocol, independence, population-risk, and probability-proof closure remain unclaimed.
