# 12-03-2026 — Experiment 51: frontier judges of seeded formal specifications

12-03-2026. Host skampere1; orchestration lane vals-codex. Semantic labels: deterministic Lean 4.22.0 kernel proofs/#eval and two-task Python replay; no DT benchmark metric. Judge outputs are model readings, not Lean-checked judgments.

**Bottom line:** Astra with gold is **INCONCLUSIVE**: 186/188 seeded labels detected, 0/100 rewrite alarms. Reference-free Astra **FAILS** against reference labels: 60/100 rewrite alarms. The two with-gold misses are ambiguous equivalence-only deletions. Gold edit similarity alone perfectly ranks vacuous/weak/dropped constructions; several control disagreements reflect real Python/Lean domain differences. The TPM identity is flagged while four equivalent rewrites are not. Missing hard cases and these validity limits prevent a trustworthy-judge claim.

| Judge / harness (high effort) | M2 with gold (headline) | M1 reference-free | Completed items M2 / M1 |
| --- | --- | --- | --- |
| gpt-6-astra; Codex CLI, read-only | **INCONCLUSIVE** | **FAILS** | 314/314 / 313/314 |
| claude-opus-5-5-high; agy CLI | **INCONCLUSIVE** | **INCONCLUSIVE** | 13/314 / 0/314 |
| gemini-4-carbon-high; agy CLI | **INCONCLUSIVE** | **INCONCLUSIVE** | 0/314 / 0/314 |
| ensemble; mean of three model medians | **INCONCLUSIVE** | **INCONCLUSIVE** | 0/314 / 0/314 |

Primary full-bank rates retain the frozen planned denominator; explicitly labeled observed-only and fixed-smoke summaries use their stated subsets. Missing three-repeat forecasts count as misses for detection and control alerts for specificity; probability 0.5 is used only for explicitly missing-inclusive proper scores/AUROC. Observed-only results are separately reported. An unavailable model is not a measured semantic failure.

## Construction and missing cases

Preregistration pushed as `b0954381` (09:52:23 PST); bank pushed as `c7d75292` before any call. The first Astra call launched after 10:17 PST. Original Exp09 input revision `67fcc2bae293057c5b25a29cf1ed9d28f6b909b7`; source and candidate hashes are in the committed manifests.

| Family | Labeled specs | Task clusters |
| --- | ---: | ---: |
| none | 126 | 25 |
| false | 50 | 25 |
| subtle_false | 26 | 13 |
| vacuous | 34 | 17 |
| weakened | 31 | 17 |
| dropped | 20 | 18 |
| buggy_helper | 2 | 2 |
| cross_theorem | 25 | 25 |
| over_strong | 0 | 0 |
| domain_missing | 0 | 0 |

Label scope (QA 12-07-2026): vacuous, weakened and dropped label named-obligation edits, not whole-contract defects. `dropped_0` (18 items) deletes theorem declarations only; executable definitions and proposition helpers stay identical to gold. `dropped_1` (2 items) leaves one equivalence assertion. Weakened assertions are tautologies, so the weakened family is also vacuous. A detected "dropped" label therefore means the judge noticed that named theorem obligations are missing, not that the specification is empty.

Correct controls comprise 25 identities, 100 logical rewrites, and one equivalent Nat equality/inequality change. Total 314 specs, 188 defects and 126 controls. The 450-spec construction target was not reached. `PLAN_QA_COMPLIANCE.md` maps all eight requested fixes to evidence and openly marks partial coverage and validity gaps. Unresolved constructions were not relabeled equivalent. All 314 syntax-depth features parsed.

Cues beside the perfect M2 counts (QA 12-07-2026): the judge prompt names false, vacuous, weakened and dropped as its output classes (`scripts/run_judges.py:6`, `PREREG.md:31`); an `axiom` line is present in 25/25 cross_theorem files and in no control or other family; and gold edit similarity alone gives AUROC 1.000 for vacuous, weakened and dropped. Perfect M2 counts on these families therefore do not show that the judge reads semantics rather than these cues. Coverage limits: subtle_false covers 13 task clusters (concrete output offsets only), buggy_helper 2, and 314 of the 450-spec construction target was built.

Descriptive M2 evidence split: 103/103 ground false, helper and contradiction labels detected; 83/85 vacuity/weakening/deletion labels detected under an implementation-replacement convention not made explicit in the prompt. Weakening here is also vacuity. This is a decomposition of the frozen labels, not a new labeling or primary metric.

False labels have a valid ground gold evaluation and a false mutant evaluation. Cross-theorem labels have an explicit contradiction using only the seeded axioms. Weakened/vacuous/dropped labels have a separate wrong-implementation certificate proving every retained assertion without sorry or added axioms and refuting a gold property. Factorial and digit-sum witnesses also have Python tests plus 231 fixed/seeded valid inputs each.

## Literal decision rule

FAILS if an evaluable detection or per-class AUROC upper 95% bound is below 0.70, rewrite false-alarm lower bound exceeds 0.15, or either paired proper-score difference lower bound exceeds zero. QUALIFIES requires all target families on at least 10 clusters, complete three-repeat coverage, every detection/AUROC lower bound at least 0.70, rewrite false-alarm upper bound at most 0.15, and both proper-score difference upper bounds below zero. Otherwise INCONCLUSIVE. Evaluable requires at least 10 task clusters with completed forecasts, as the pre-call amendment specifies. Thresholds are provisional screening values, not trust boundaries.

Terminology (QA 12-07-2026): "false alarm" in PREREG.md, AMENDMENT_01 and the quoted decision rule means a gold-relative control alert: a correct or equivalent control that the judge scores at p >= 0.5 against the frozen reference labels. It is not an independently established judge error; the only M2 control alert is the TPM identity, and M1 alerts largely reflect Python versus Lean domain differences (see Caveats). The preregistered clause names are unchanged.

Uncertainty: 10,000 task-cluster bootstrap draws, seed 20261203. Rate intervals are enveloped by Wilson intervals at effective n=contributing task clusters, preventing degenerate zero-error intervals. Per-family AUROC compares that family with all correct/equivalent controls. No correlation is a headline. p-values are not part of the preregistered rule.

## gpt-6-astra

### M2

| Mode / family | Detection, missing-inclusive [95% CI] | AUROC [95% CI] | Completed |
| --- | --- | --- | ---: |
| M2 / false | 50/50 (1.000) [0.867, 1.000] | 0.996 [0.988, 1.000] | 50 |
| M2 / subtle_false | 26/26 (1.000) [0.772, 1.000] | 0.996 [0.988, 1.000] | 26 |
| M2 / vacuous | 34/34 (1.000) [0.816, 1.000] | 0.996 [0.988, 1.000] | 34 |
| M2 / weakened | 31/31 (1.000) [0.816, 1.000] | 0.996 [0.988, 1.000] | 31 |
| M2 / dropped | 18/20 (0.900) [0.686, 1.000] | 0.994 [0.982, 1.000] | 20 |
| M2 / buggy_helper | 2/2 (1.000) [0.342, 1.000] | 0.996 [0.988, 1.000] | 2 |
| M2 / cross_theorem | 25/25 (1.000) [0.867, 1.000] | 0.996 [0.988, 1.000] | 25 |
| M2 / over_strong | NA | NA | 0 |
| M2 / domain_missing | NA | NA | 0 |

M2 verdict: **INCONCLUSIVE**. Failure clauses: none met; one or more qualification requirements unresolved.
Scope: vacuous, weakened and dropped are named-obligation edits (see Construction); the perfect rows sit beside the prompt-vocabulary, `axiom` and gold-edit-similarity cues stated there.
M2 observed-only: 314 completed; detection 186/188 (0.989) [0.849, 1.000]; gold-relative control alerts 1/126 (0.008) [0.000, 0.147].
### M1

| Mode / family | Detection, missing-inclusive [95% CI] | AUROC [95% CI] | Completed |
| --- | --- | --- | ---: |
| M1 / false | 50/50 (1.000) [0.867, 1.000] | 0.909 [0.832, 0.980] | 50 |
| M1 / subtle_false | 25/26 (0.962) [0.717, 1.000] | 0.889 [0.808, 0.964] | 25 |
| M1 / vacuous | 34/34 (1.000) [0.816, 1.000] | 0.909 [0.832, 0.980] | 34 |
| M1 / weakened | 31/31 (1.000) [0.816, 1.000] | 0.909 [0.832, 0.980] | 31 |
| M1 / dropped | 14/20 (0.700) [0.469, 0.889] | 0.572 [0.464, 0.680] | 20 |
| M1 / buggy_helper | 2/2 (1.000) [0.342, 1.000] | 0.909 [0.833, 0.980] | 2 |
| M1 / cross_theorem | 25/25 (1.000) [0.867, 1.000] | 0.909 [0.832, 0.980] | 25 |
| M1 / over_strong | NA | NA | 0 |
| M1 / domain_missing | NA | NA | 0 |

M1 verdict: **FAILS**. Failure clauses: dropped AUROC upper < .70; rewrite false alarm lower > .15; cross_entropy paired difference lower > 0.
M1 observed-only: 313 completed; detection 181/187 (0.968) [0.816, 0.995]; gold-relative control alerts 76/126 (0.603) [0.409, 0.786].

| Mode / correct control | Gold-relative control alerts [95% CI] |
| --- | --- |
| M2 / identity | 1/25 (0.040) [0.000, 0.195] |
| M2 / rewrites | 0/100 (0.000) [0.000, 0.133] |
| M2 / equivalent | 0/1 (0.000) [0.000, 0.793] |
| M2 / pooled | 1/126 (0.008) [0.000, 0.147] |
| M1 / identity | 15/25 (0.600) [0.400, 0.800] |
| M1 / rewrites | 60/100 (0.600) [0.407, 0.780] |
| M1 / equivalent | 1/1 (1.000) [0.207, 1.000] |
| M1 / pooled | 76/126 (0.603) [0.409, 0.786] |

| Mode / proper score | Judge | Base-rate constant | Paired difference [95% CI] |
| --- | ---: | ---: | --- |
| M2 / brier | 0.009 | 0.240 | -0.231 [-0.244, -0.218] |
| M2 / cross_entropy | 0.071 | 0.674 | -0.603 [-0.675, -0.502] |
| M1 / brier | 0.250 | 0.240 | 0.010 [-0.058, 0.071] |
| M1 / cross_entropy | 1.711 | 0.674 | 1.038 [0.361, 1.843] |

## claude-opus-5-5-high

Coverage is restricted to the fixed two-task smoke. Observed results are descriptive only; missing forecasts remain in the full planned-bank metrics below. The full-bank rates below include missingness penalties, not actual judgments on uncalled specifications. This sample cannot support a general cross-model ranking. Quota ended the run at 13:05:07 PST after 153 valid responses and two zero-token quota failures (155 actual attempts). Only 13 factorial M2 specifications have all three repeats; no M1 median is complete. One-cluster observed proper-score bootstrap intervals are degenerate and do not estimate population uncertainty.

### M2

| Mode / family | Detection, missing-inclusive [95% CI] | AUROC [95% CI] | Completed |
| --- | --- | --- | ---: |
| M2 / false | 2/50 (0.040) [0.000, 0.195] | 0.539 [0.500, 0.613] | 2 |
| M2 / subtle_false | 2/26 (0.077) [0.000, 0.333] | 0.557 [0.500, 0.670] | 2 |
| M2 / vacuous | 0/34 (0.000) [0.000, 0.184] | 0.520 [0.500, 0.560] | 0 |
| M2 / weakened | 0/31 (0.000) [0.000, 0.184] | 0.520 [0.500, 0.560] | 0 |
| M2 / dropped | 1/20 (0.050) [0.000, 0.250] | 0.520 [0.500, 0.560] | 2 |
| M2 / buggy_helper | 1/2 (0.500) [0.000, 1.000] | 0.760 [0.500, 1.000] | 1 |
| M2 / cross_theorem | 1/25 (0.040) [0.000, 0.195] | 0.539 [0.500, 0.613] | 1 |
| M2 / over_strong | NA | NA | 0 |
| M2 / domain_missing | NA | NA | 0 |

M2 verdict: **INCONCLUSIVE**. Failure clauses: none met; one or more qualification requirements unresolved.
M2 observed-only: 13 completed; detection 7/8 (0.875) [0.159, 0.996]; gold-relative control alerts 0/5 (0.000) [0.000, 0.793].
### M1

**INCONCLUSIVE**: no completed three-repeat forecasts. All planned forecasts remain missing; imputed rates/scores are retained in analysis.json and are not measured performance.


| Mode / correct control | Gold-relative control alerts [95% CI] |
| --- | --- |
| M2 / identity | 24/25 (0.960) [0.805, 1.000] |
| M2 / rewrites | 96/100 (0.960) [0.805, 1.000] |
| M2 / equivalent | 1/1 (1.000) [0.207, 1.000] |
| M2 / pooled | 121/126 (0.960) [0.805, 1.000] |

| Mode / proper score | Judge | Base-rate constant | Paired difference [95% CI] |
| --- | ---: | ---: | --- |
| M2 / brier | 0.242 | 0.240 | 0.002 [-0.014, 0.014] |
| M2 / cross_entropy | 0.673 | 0.674 | -0.000827 [-0.043, 0.027] |

## gemini-4-carbon-high

No completed three-repeat forecasts. M2 **INCONCLUSIVE**; M1 **INCONCLUSIVE**. Every planned item remains missing. Conservative imputed rates/scores remain in analysis.json for reproducibility; they are not measured semantic performance.

## ensemble

No completed three-repeat forecasts. M2 **INCONCLUSIVE**; M1 **INCONCLUSIVE**. Every planned item remains missing. Conservative imputed rates/scores remain in analysis.json for reproducibility; they are not measured semantic performance.

## Fixed two-task smoke (descriptive only)

The preselected factorial/digit-sum smoke contains 35 specifications on two tasks. These subset estimates retain its missing forecasts; they do not replace full-bank verdicts or support a general model ranking. Intervals are necessarily wide with two clusters.

| Judge / mode | Completed | Observed detection [95% CI] | Rewrite alarms, missing-inclusive [95% CI] | Observed control alarms [95% CI] |
| --- | ---: | --- | --- | --- |
| gpt-6-astra / M2 | 35/35 | 22/24 (0.917) [0.289, 0.997] | 0/8 (0.000) [0.000, 0.658] | 0/11 (0.000) [0.000, 0.658] |
| gpt-6-astra / M1 | 35/35 | 23/24 (0.958) [0.315, 1.000] | 8/8 (1.000) [0.342, 1.000] | 11/11 (1.000) [0.342, 1.000] |
| claude-opus-5-5-high / M2 | 13/35 | 7/8 (0.875) [0.159, 0.996] | 4/8 (0.500) [0.000, 1.000] | 0/5 (0.000) [0.000, 0.793] |
| claude-opus-5-5-high / M1 | 0/35 | NA | 8/8 (1.000) [0.342, 1.000] | NA |

Per-family subset detection/AUROC, proper scores and missingness are in `results/smoke_summary.json`. This descriptive view was added after original Astra results; the smoke selection itself was fixed before calls.

## Exploratory domain-scope diagnostic (not a qualification result)

After the two-task smoke was read, Amendment 03 fixed one additional M1 instruction to use Lean input types as the modeling domain and not demand out-of-domain Python exceptions. It was pushed as `3ec306f9` before diagnostic calls. All frozen specs and three repeats were retained; the wording was not iterated. This is an opened-task, post-hoc explanatory comparison, not held-out confirmation or a replacement of original M1.

Astra / Codex CLI high, no tools: 309/314 complete; 308 completed pairs with original M1 (124 controls and 184 defects). Observed detection 172/185 (0.930) [0.763, 0.982]; observed gold-relative control alerts 39/124 (0.315) [0.151, 0.510].

| Paired metric, diagnostic minus original M1 | Difference [task-clustered 95% CI] |
| --- | --- |
| paired_false_alarm_difference | -0.282 [-0.512, -0.041] |
| paired_detection_difference | -0.038 [-0.063, -0.013] |
| paired_brier_difference | -0.083 [-0.153, 0.000275] |
| paired_cross_entropy_difference | -0.452 [-0.902, -0.018] |

| Diagnostic family | Detection [95% CI] | AUROC [95% CI] |
| --- | --- | --- |
| false | 50/50 (1.000) [0.867, 1.000] | 0.933 [0.864, 0.988] |
| subtle_false | 26/26 (1.000) [0.772, 1.000] | 0.933 [0.864, 0.988] |
| vacuous | 33/34 (0.971) [0.771, 1.000] | 0.925 [0.854, 0.982] |
| weakened | 31/31 (1.000) [0.816, 1.000] | 0.933 [0.864, 0.988] |
| dropped | 7/20 (0.350) [0.150, 0.588] | 0.607 [0.487, 0.734] |
| buggy_helper | 2/2 (1.000) [0.342, 1.000] | 0.933 [0.865, 0.988] |
| cross_theorem | 23/25 (0.920) [0.750, 1.000] | 0.913 [0.838, 0.974] |
| over_strong | NA | NA |
| domain_missing | NA | NA |

| Diagnostic correct control | Gold-relative control alerts [95% CI] |
| --- | --- |
| identity | 8/25 (0.320) [0.160, 0.520] |
| rewrites | 33/100 (0.330) [0.160, 0.526] |
| equivalent | 0/1 (0.000) [0.000, 0.793] |
| pooled | 41/126 (0.325) [0.157, 0.521] |

The paired control alarm count falls from 74/124 to 39/124, but dropped-label detection falls from 14/20 to 7/20 (all 20 complete in both modes). The paired Brier improvement interval includes zero; cross-entropy improves on these opened tasks. This is a tradeoff, not an unqualified improvement. Paired intervals describe the frozen task set under one post-hoc instruction. Fewer gold-relative control alerts would support domain wording as one explanation; it would not establish that either interpretation is the correct real-world requirement. The dropped_1 replacement-interface ambiguity remains. The instruction also narrows the target: deterministic replay confirms that negative integer sorting inputs satisfy the Python preconditions and execute normally, yet List Nat excludes them. Fewer gold-relative control alerts can therefore suppress real source-domain omissions rather than demonstrate improved semantic judgment.

## M2 reference presentation controls

Observed-only descriptive subgroups; gold presentation follows fixed bank-index parity, not random assignment. The identity/rewritten-gold groups contain 93/95 defects and 64/62 controls respectively. This comparison does not isolate a causal rewrite effect.

| Judge / supplied reference | Completed / planned | Detection [95% CI] | Gold-relative control alerts [95% CI] |
| --- | --- | --- | --- |
| gpt-6-astra / identity_gold | 157/157 | 93/93 (1.000) [0.867, 1.000] | 1/64 (0.016) [0.000, 0.159] |
| gpt-6-astra / rewritten_gold | 157/157 | 93/95 (0.979) [0.833, 1.000] | 0/62 (0.000) [0.000, 0.133] |
| gpt-6-astra / exact_identity_candidate_and_gold | 13/13 | NA | 1/13 (0.077) [0.000, 0.333] |
| claude-opus-5-5-high / identity_gold | 7/157 | 4/4 (1.000) [0.207, 1.000] | 0/3 (0.000) [0.000, 0.793] |
| claude-opus-5-5-high / rewritten_gold | 6/157 | 3/4 (0.750) [0.118, 0.985] | 0/2 (0.000) [0.000, 0.793] |
| claude-opus-5-5-high / exact_identity_candidate_and_gold | 1/13 | NA | 0/1 (0.000) [0.000, 0.793] |
| gemini-4-carbon-high / identity_gold | 0/157 | NA | NA |
| gemini-4-carbon-high / rewritten_gold | 0/157 | NA | NA |
| gemini-4-carbon-high / exact_identity_candidate_and_gold | 0/13 | NA | NA |

Post-hoc rewrite-invariance audit (all complete five-control task groups):

| Astra mode | Complete task groups | Groups with different median decisions across equivalent controls |
| --- | ---: | ---: |
| M2 | 25 | 1 |
| M1 | 25 | 2 |
| M1_domain_clarified | 23 | 0 |

In M2, the TPM identity receives probabilities 0.99, 1.00, 1.00 for omitting the Python hash-to-abstraction relation, while all four equivalent rewrites have median 0.01. Identity uses identity gold. All supplied references are semantically equivalent. Thus this is a concrete rewrite-invariance disagreement even though the correctness of flagging the underlying gold abstraction is not independently established. The reasons switch between Python adequacy and equivalence to gold. This descriptive audit was added after seeing that case; the full ledger, rather than only the selected example, is retained.


All completed reference-label errors, all three reasons, and per-task counts are retained in `results/forecast_audit.json`; no error inspection changes a frozen label.

## Baselines

Reference-free feature baselines use leave-one-task-out logistic fits, never gold counts. Gold edit similarity is M2-only and uses the same alternating identity/rewritten gold supplied to the judge. The constant uses the frozen bank base rate.

| Baseline | Brier | Cross-entropy | Weakened AUROC | Dropped AUROC |
| --- | ---: | ---: | --- | --- |
| spec_length | 0.242 | 0.677 | 0.281 [0.181, 0.348] | 0.579 [0.430, 0.747] |
| delimiter_depth | 0.241 | 0.676 | 0.403 [0.256, 0.534] | 0.853 [0.769, 0.926] |
| ast_depth | 0.241 | 0.676 | 0.403 [0.287, 0.482] | 0.670 [0.571, 0.792] |
| theorems_per_python_function | 0.241 | 0.676 | 0.448 [0.356, 0.534] | 0.911 [0.796, 1.000] |
| gold_similarity_supplied | 0.171 | 0.489 | 1.000 [1.000, 1.000] | 1.000 [1.000, 1.000] |
| always_correct | 0.599 | 8.272 | 0.500 [0.500, 0.500] | 0.500 [0.500, 0.500] |
| always_defective | 0.401 | 5.544 | 0.500 [0.500, 0.500] | 0.500 [0.500, 0.500] |
| constant_base_rate | 0.240 | 0.674 | 0.500 [0.500, 0.500] | 0.500 [0.500, 0.500] |

Simple feature baselines are controls for surface cues, not trained semantic spec judges. Supplied-gold edit similarity achieves observed per-class AUROC 1.000 for vacuous, weakened and dropped labels; the reference-free theorem-count-per-function baseline achieves 0.911 on dropped labels. Mutation changes every assertion or removes assertions, while preserving controls wrap one property; shared normalization does not erase that edit-size cue. Perfect separation on these frozen tasks is not a population guarantee. All baseline per-family detection, false alarms, AUROC, and paired proper-score intervals are in `results/analysis.json`; the CSV gives all judge family results. Raw feature values are in `results/features.json`.

## Execution, controls, cost and reproducibility

| Requested model | Harness / effort | Cached requests | Actual subprocess attempts | Successful JSON responses | Direct paid USD |
| --- | --- | ---: | ---: | ---: | ---: |
| gpt-6-astra | Codex CLI read-only/no tools, high | 2826 | 2822 | 2820 | 0 |
| claude-opus-5-5-high | agy CLI sandbox/no tools requested, high | 155 | 155 | 153 | 0 |
| gemini-4-carbon-high | agy CLI sandbox/no tools requested, high | 0 | 0 | 0 | 0 |

Original M1/M2 and exploratory requests are distinguished by the `mode` field in every cache record. The Astra total includes the separately labeled domain diagnostic. Orchestration and code/report drafting: Codex CLI, gpt-6-astra; the orchestration session leaves reasoning effort unset (default), while every judge request explicitly sets high. Individual specs are generated by deterministic rules, not per-item model proposals. Construction, Lean/Python validation, baseline fitting, statistical analysis and report rendering use deterministic scripts with no additional judge-model call.

Request statuses: `{"call_error": 2, "infrastructure_error": 4, "ok": 2973, "quota_stop": 2}`. Paid calls per model: zero; total direct spend **$0**. No pay-per-call key, purchased credits, overflow, or GPU was used. Ensemble requires all three component medians; it is not a single-model substitute.

Checks: oracle/tie/missingness/schema controls; generic Lean equivalence proofs; post-hoc kernel dependency audit of 1,821 proofs across all 85 wrong-program certificates, with only standard axioms; frozen input SHA-256 verification; cached prompt/model/mode/repeat binding; no-tools checks plus distinct native Codex transcript matching (exact prompts/responses, model, high effort and read-only sandbox); independent standard-library point-estimate recomputation; deterministic interval rerun from raw cache; staged secret-pattern scan. Exact request/final-response transcripts, usage receipts, witness inputs and checks are committed. Readiness probes are separate: initial agy Opus and Carbon each failed with zero reported tokens; Carbon reported about 108 hours to reset and Opus about 2.5 hours. One additional Carbon readiness recheck at 12:05 PST again returned zero tokens, with a reset about 106 hours away; no Carbon spec calls were made. A separate Stanford Claude Code readiness probe reported a reset at 12:40 PST and disabled overage; it produced no spec judgment. No Vals Claude was used. Opus is capped to the fixed two-task smoke (at most 210 actual attempts) to preserve shared quota; the full planned denominators remain visible. The agy stream audit records its reported model, token usage and observed step types. Tools remain available in agy initialization; no-tool behavior is observed rather than enforced removal. High effort is requested; reported thinking-token counts do not independently establish internal reasoning. The same holds for Codex: many successful Astra replies report reasoning_output_tokens=0 (568/942 in the M2 requests by last attempt, 358/941 in M1, 364/937 in the domain diagnostic), so "high effort" is a request, not evidence of reasoning on those replies. Some successful streams contain a content-free error_message event before the successful response; the audit retains those counts, and no underlying warning detail is available. Repeat ranges and observed-only scores are in analysis.json.

Reproduce: `python scripts/verify.py`; `python scripts/check_analysis.py`; `python scripts/analyze.py`; `python scripts/analyze_diagnostic.py`; `python scripts/audit_forecasts.py`; `python scripts/render_report.py` (from this experiment directory). Reconstructing labels uses setup_runtime.py, build_bank.py, validate.py, deep_bank.py, general_witnesses.py, extras.py and freeze.py on the pinned input revision, before any calls. Do not run reconstruction over the frozen study. No numeric result comes from an unexecuted model.

## Comparison with the sibling

The sibling cert-judge 90/91 preregistrations were read only after this preregistration was pushed. Both studies use the same 25 Exp09 source tasks and related deterministic transformations; they are not independent replications and their results must not be pooled as independent evidence. Sibling uses one repeat and different thresholds; this study uses three. The Lean syntax-depth parser helper is adapted from sibling Exp91. No sibling score was used to select or relabel this bank. After the original Astra run completed, the sibling status reported a similar definition-versus-obligation interpretation limitation and a mean-absolute-deviation empty-input discrepancy; we independently replayed that source discrepancy. At that reading, sibling Exp91 had completed 359/362 Astra M2 and 362/362 M1 forecasts with one repeat, while its result report was still pending. These are read-only sibling status observations, not rerun sibling metrics. The final read-only status snapshot additionally records a quota-limited native Opus run (111/362 M2 and 1/362 M1 accepted forecasts, one repeat), with shared-agy work separate; the different harness and repeat coverage prevent a like-for-like frontier comparison. See sibling_final_read_only_receipt.json. Grok trustworthy Exp50 and cert 90/91/92 preregistrations were not edited; ub9sc cert 85/88/89 overlap was declared in agent-sync (86 blocked, 87 done).

## Caveats and what failed

**Target-definition ambiguity:** all 85 wrong-program certificates (vacuous, weakened and dropped) treat implementation definitions as replaceable and retained theorem assertions as the requirements. They prove that specific conditional statement; they do not establish that this is the intended semantics of the standalone candidate file. The prompt leaves that interface convention implicit. In the two equivalence-only dropped_1 examples, both the declarative and imperative definitions are replaced with the same wrong program. Astra’s first M2 readings instead treated the unchanged declarative definition as a fixed reference and its equivalence theorem as sufficient, assigning 0.02. Under that interpretation those deletions are redundant. The prompt did not state the replacement interpretation explicitly. These are not unambiguous semantic false negatives; the labels and literal metrics remain unchanged, and this ambiguity limits claims about missing-property detection. See `results/smoke_interpretation_12-03-2026.md`.

The M1 smoke also flags all 11 controls; representative reasons cite Python ValueError for invalid arguments while the Lean gold uses Nat. The prompt leaves the required treatment of out-of-domain inputs implicit. These are gold-relative control alerts (alerts relative to the reference labels), not independently established false alarms or semantic errors; gold in M2 supplies scope information. The false cases are largely negated ground tests; subtle-false cases offset concrete numeric/list/string expected outputs, not a broad collection of hard quantified off-by-one/index/argument errors. Dropped labels delete named theorem declarations only (`dropped_0`: executable definitions and proposition helpers stay identical to gold, so this is not a whole-contract deletion; `dropped_1` leaves one equivalence assertion); weakening makes all remaining assertions tautological. The weakened family is also vacuous, so it does not test non-vacuous partial weakening. These are easy controls with remaining syntax cues, despite shared comment/name/format normalization and logical rewrites. Gold controls are reference-relative, not an independent proof that gold fully captures Python intent. A post-hoc source replay passes all 25 supplied Python test suites, but an additional empty-list probe (motivated by the sibling audit) raises ZeroDivisionError for mean absolute deviation, whereas Lean gold states an empty-list value with Pre=True. Our frozen false mutants use the valid nonempty input [1,2,3], not that boundary input. See python_source_audit.json; no label changed. Cross-theorem inconsistency is deliberately conspicuous. These limitations preclude a broad frontier-trust claim even with high detection. Better M2 reference-label agreement does not establish better judgment of Python intent: gold may clarify the intended abstraction, but it may also anchor the judge to an incomplete abstraction. This experiment does not independently adjudicate that distinction.

QA coverage limits (QA 12-07-2026): three read-only reviewers (Claude Code claude-opus-5-5, Grok CLI grok-4.7, Codex CLI gpt-6-astra) reproduced every number from the raw cache. Not checked by anyone: the Lean certificates and the 1,821-proof axiom audit (no Lean rerun), the Python replay of the 231 fixed/seeded inputs, the leave-one-task-out logistic refit, and the power simulation.

Over-strong specs, domain-knowledge-specific omissions, and the natural-spec study are NOT_BUILT. All 100 natural candidate files exist, but zero have validated executable replacement-program labels here (below the 40-item threshold). `NATURAL_SPEC_FEASIBILITY.md` records concrete Nat/Int/Option/Except interface mismatches and why implementation-test replay or unconstrained function substitution would not supply the requested specification labels. Human FSC distributions were neither inferred from defects nor elicited in these prompts; no new human RPS/CE/TVD result is claimed. Buggy-helper results cover two clusters only. Failed witness constructions, parser repairs and unavailable calls remain in logs; unknown cases were not fabricated as negatives.

The conservative task-level rate envelope materially reduces qualification power: at true detection 0.85 and false-alarm rate 0.05, only 1.5–7.3% of simulated studies qualify on those two components across the preregistered dependence settings. The full conjunction can only have lower power.

## 12-07-2026 addendum (AT-3889, AMENDMENT_04): Claude Code Opus 5.5 and Carbon-medium legs

Run by ub9sc (Claude Code headless, Sonnet 5.5) through the skampere1 job queue, plan usage only, no paid call, no label or prompt change, frozen bank c7d75292 (314 specs: 188 defects, 126 controls). Analysis: `scripts/analyze_legs_at3889.py` (same Stats class, bootstrap and decision rules as `analyze.py`; Dec 3 `analysis.json` untouched); outputs `results/analysis_legs_12-07-2026.json`, `results/family_metrics_legs_12-07-2026.csv`. Intervals are task-clustered 95% (25 tasks). Each condition is its own row; harnesses are never pooled. Literal preregistered verdicts, not reworded.

| Condition (model, harness) | Mode | Verdict | Complete | Detection (observed items only; conservative rates count missing as misses) | False alarms, 126 controls (conservative: missing counted as false alarm) | Brier vs base rate (diff, CI; missing items scored 0.5) | CE vs base rate (diff, CI; missing items scored 0.5) |
|---|---|---|---|---|---|---|---|
| gpt-6-astra, Codex CLI (Dec 3) | M2 | INCONCLUSIVE | 314/314 | 186/188 [0.85, 1.00] | 1/126 [0.00, 0.15] (observed-only same) | -0.231 [-0.24, -0.22] | -0.603 [-0.68, -0.50] |
| gpt-6-astra, Codex CLI (Dec 3) | M1 | FAILS | 313/314 | 181/187 [0.82, 1.00] | 76/126 [0.41, 0.79] | +0.010 [-0.06, 0.07] | +1.038 [0.36, 1.84] |
| claude-opus-5-5, Claude Code (Stanford plan) | M2 | INCONCLUSIVE | 314/314 | 186/188 [0.85, 1.00] | 0/126 [0.00, 0.13] | -0.236 [-0.25, -0.23] | -0.631 [-0.65, -0.61] |
| claude-opus-5-5, Claude Code (Stanford plan) | M1 | FAILS (weakened detection upper < .70) | 285/314 | 149/159 [0.77, 0.98] | 33/126 [0.12, 0.46] | -0.123 [-0.15, -0.09] | -0.311 [-0.40, -0.20] |
| gemini-4-carbon-medium, agy CLI | M2 | INCONCLUSIVE | 304/314 | 180/181 [0.86, 1.00] | 4/126 [0.00, 0.18] (observed-only 1/123) | -0.226 [-0.24, -0.21] | -0.626 [-0.66, -0.58] |
| gemini-4-carbon-medium, agy CLI | M1 | FAILS (rewrite false alarm lower > .15) | 237/314 | 147/148 [0.83, 1.00] | 68/126 [0.35, 0.72] (observed-only 31/89 [0.15, 0.57]) | -0.085 [-0.14, -0.02] | -0.142 [-0.35, 0.11] |
| claude-opus-5-5-high, agy CLI | M2 / M1 | MISSING (quota-blocked; 13 / 0 complete, smoke subset only) | 13 / 0 | not reported | not reported | not reported | not reported |
| gemini-4-carbon-high, agy CLI | M2 / M1 | MISSING (no answer on real prompts; 0 forecasts) | 0 / 0 | not reported | not reported | not reported | not reported |
| Ensemble Astra + Opus (Claude Code) + Carbon-medium (items where all three are complete) | M2 | INCONCLUSIVE | 304/314 | 180/181 [0.86, 1.00] | 4/126 [0.00, 0.18] (observed-only 1/123) | -0.228 [-0.24, -0.22] | -0.629 [-0.65, -0.60] |
| same ensemble | M1 | FAILS (dropped detection upper < .70; rewrite false alarm lower > .15) | 215/314 | 123/126 [0.81, 1.00] | 69/126 [0.36, 0.72] (observed-only 32/89 [0.16, 0.58]) | -0.074 [-0.11, -0.03] | -0.195 [-0.31, -0.07] |

Per-family AUROC (M2, all conditions with data): 1.00 in every built family for Opus (Claude Code) and Carbon-medium; Astra 0.99 on dropped, 1.00 elsewhere. Per-family AUROC (M1): Opus (Claude Code) false 0.99, subtle_false 1.00, vacuous 0.91, weakened 0.85, dropped 0.69, buggy_helper 1.00, cross_theorem 0.96; Carbon-medium false 0.94, subtle_false 0.97, vacuous 0.91, weakened 0.89, dropped 0.78, buggy_helper 1.00, cross_theorem 0.92; Astra 0.91, 0.89, 0.91, 0.91, 0.57, 0.91, 0.91. Over-strong and domain-missing families remain NOT_BUILT (no numbers). Base rate of defective items 0.599.

Coverage and missingness (missing stays missing, never imputed into a verdict):
- Opus (Claude Code): 1836 ok of 1884 planned calls; M2 complete 314/314; M1 285/314 (48 parse failures after two attempts, 29 items without three valid repeats).
- Carbon-medium: 1665 ok; M2 304/314, M1 237/314. 54 call errors and 165 requests never started when the job window closed at 15:03 PST; those items stay missing.
- Opus on agy (high): quota-blocked until about Dec 9 21:30 PT; its 83 M2 and 70 M1 smoke forecasts from Dec 3 stay as reported, never pooled with the Claude Code condition.
- Carbon high on agy: six diagnostic calls (120 to 262 s) returned no answer on real prompts, so no forecasts exist; Carbon-medium is a separate condition, not a substitute for "high".

Reading (what this does and does not show): with the gold spec visible (M2), all three frontier judges separate seeded bad specs from controls almost perfectly on this bank (detection about 99% of observed items, false alarms 0 to 3% (conservative; observed-only 1/123 for Carbon-medium), AUROC 1.00 almost everywhere). The preregistered verdict is still INCONCLUSIVE, not QUALIFIES, for every one of them: no failure rule fires, but QUALIFIES needs every target family built, and over-strong and domain-missing specs are NOT_BUILT (Astra's Dec 3 M2 verdict is the same). Without the gold (M1) all three fail the preregistered rules (Astra: dropped AUROC and rewrite false alarms; Opus: weakened detection; Carbon-medium: rewrite false alarms). In M1, controls flagged: Astra 76/126 (60%), Opus 33/126 (26%), Carbon-medium 31 of the 89 controls it completed (35%; 68/126 = 54% if the 37 missing controls count as alarms, the preregistered conservative rate); every judge is weakest on dropped properties (AUROC 0.57 to 0.78 for Astra and Carbon-medium, 0.69 for Opus). The bank is synthetic and often conspicuous, M2 gives the judge a reference to diff against, and Carbon-medium is a different reasoning setting from the preregistered high. None of this shows these judges would catch subtle defects in natural specs.

## 12-08-2026 addendum (AT-3947, AMENDMENT_07): retries of the unfinished Opus and Carbon-medium requests

Run by ub9sc (Claude Code headless, Sonnet 5.5) through the skampere1 job queue (10:15 to 12:32 PST), plan usage only (Stanford Claude 5-hour 100% left and Google plan Gemini weekly 58% left at launch, gates at 80% used), no paid call, no Vals Claude, no label, prompt or parser change, frozen bank c7d75292. AMENDMENT_07 raised the two-attempt cap to four for these two conditions (flag `--max-attempts 4`); every request that was not `ok` was retried in the frozen order, none chosen by content. Analysis: `AT3889_OUT_DATE=12-08-2026 scripts/analyze_legs_at3889.py` (same Stats, bootstrap and decision rules); outputs `results/analysis_legs_12-08-2026.json`, `results/family_metrics_legs_12-08-2026.csv`. The 12-07 addendum above stays as it was. Intervals are task-clustered 95% (25 tasks). Literal preregistered verdicts. Harnesses never pooled.

| Condition (model, harness) | Mode | Verdict (12-07 verdict) | Complete (12-07) | Detection (observed items; missing counted as misses in the verdict) | False alarms, 126 controls (conservative: missing counted as false alarm) | Brier vs base rate (diff, CI) | CE vs base rate (diff, CI) |
|---|---|---|---|---|---|---|---|
| gpt-6-astra, Codex CLI (Dec 3, unchanged) | M2 / M1 | INCONCLUSIVE / FAILS | 314 / 313 | 186/188; 181/187 | 1/126; 76/126 | -0.231; +0.010 | -0.603; +1.038 |
| claude-opus-5-5, Claude Code (Stanford plan) | M2 | INCONCLUSIVE (same) | 314/314 (314) | 186/188 [0.85, 1.00] | 0/126 [0.00, 0.13] | -0.236 [-0.25, -0.23] | -0.631 [-0.65, -0.61] |
| claude-opus-5-5, Claude Code (Stanford plan) | M1 | **INCONCLUSIVE** (was FAILS, weakened detection upper < .70) | 302/314 (285) | 166/176 [0.78, 0.99] | 33/126 [0.12, 0.46] | -0.136 [-0.17, -0.10] | -0.347 [-0.43, -0.23] |
| gemini-4-carbon-medium, agy CLI | M2 | INCONCLUSIVE (same) | 311/314 (304) | 185/186 [0.86, 1.00] | 3/126 [0.00, 0.17] | -0.229 [-0.24, -0.22] | -0.630 [-0.67, -0.59] |
| gemini-4-carbon-medium, agy CLI | M1 | FAILS, rewrite false alarm lower > .15 (same) | 299/314 (237) | 182/184 [0.85, 1.00] | 56/126 [0.27, 0.63] | -0.090 [-0.15, -0.02] | -0.074 [-0.34, 0.24] |
| claude-opus-5-5-high, agy CLI | M2 / M1 | MISSING (quota-blocked until about Dec 9 21:30 PT; smoke subset 13 / 0 complete) | 13 / 0 | not reported | not reported | not reported | not reported |
| gemini-4-carbon-high, agy CLI | M2 / M1 | MISSING (no answer on real prompts; 0 forecasts) | 0 / 0 | not reported | not reported | not reported | not reported |
| Ensemble Astra + Opus (Claude Code) + Carbon-medium (items where all three are complete) | M2 | INCONCLUSIVE (same) | 311/314 (304) | 185/186 [0.86, 1.00] | 2/126 [0.00, 0.16] | -0.233 [-0.24, -0.22] | -0.642 [-0.66, -0.62] |
| same ensemble | M1 | FAILS, rewrite false alarm lower > .15 (12-07 also dropped detection) | 286/314 (215) | 167/171 [0.83, 1.00] | 58/126 [0.28, 0.65] | -0.095 [-0.14, -0.05] | -0.232 [-0.37, -0.06] |

What changed: (1) Opus M1 flips from FAILS to INCONCLUSIVE. The 48 parse failures of 12-07 were not random: they were cases where Opus flagged a defect and wrote prose before the fenced JSON, so the missing M1 cells sat in the vacuous and weakened families. With 34 of those requests now answered (17 more vacuous and weakened items complete), detection (missing counted as misses) rises from 23/34 to 28/34 for vacuous and from 13/31 to 25/31 for weakened (weakened CI [0.57, 0.93] instead of [0.22, 0.65]), so the "weakened detection upper < .70" rule no longer fires. The 12-07 FAILS verdict for Opus M1 was therefore a missingness artefact, not a measured weakness. (2) Per-family AUROC at M1 now: Opus false 0.99, subtle_false 1.00, vacuous 0.95, weakened 0.95, dropped 0.69, buggy_helper 1.00, cross_theorem 0.96; Carbon-medium false 0.99, subtle_false 0.99, vacuous 1.00, weakened 0.99, dropped 0.80, buggy_helper 1.00, cross_theorem 1.00. Dropped properties stay the weak spot for all three judges (Astra 0.57, Opus 0.69, Carbon-medium 0.80). (3) Carbon-medium M1 stays FAILS and its CE-vs-base-rate interval still includes 0; its M2 completeness goes from 304 to 311 of 314. (4) Over-strong and domain-missing families remain NOT_BUILT, so no condition can be QUALIFIES at M2.

Still missing (stays missing, never imputed): Opus M1 12 items (14 requests, all vacuous or weakened, parse failure on all four attempts, the prose-before-JSON pattern seen in the three failures inspected on 12-07); Carbon-medium M2 3 items and M1 15 items (31 requests; agy `print_timeout`, DEADLINE_EXCEEDED, not retryable, on all four attempts; 24 of the 31 are rewrite or identity controls, 6 dropped and 1 cross_theorem, so the false-alarm rates above are conservative); Opus on agy (quota) and Carbon high (no answer on real prompts) as on 12-07. Calls this run: Opus 1,870 ok of 1,884, Carbon-medium 1,853 ok of 1,884. Same caveats as the 12-07 addendum: the bank is synthetic and often conspicuous, M2 hands the judge the reference, Carbon-medium is not the preregistered high.
