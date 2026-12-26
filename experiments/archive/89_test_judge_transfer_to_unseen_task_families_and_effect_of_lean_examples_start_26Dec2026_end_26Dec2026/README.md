# Which judge results survive family separation and changes in the visible specification? (12-26-2026)

**Doc link:** https://github.com/brando90/trustworthy-theorem-judges/tree/main/experiments/archive/89_test_judge_transfer_to_unseen_task_families_and_effect_of_lean_examples_start_26Dec2026_end_26Dec2026

[Results](results.md) · [Dated Google Doc](https://docs.google.com/document/d/1OkpusNl_TwsebkHRStoHYm6lY4DKwp1WF9dfY7SVqQM/edit) · [Paper](../../../paper_latex/ICML_2027_Trustworthy_Judges/00_main.pdf)

As of 12-26-2026, all 175 files and 449 ratings from Experiment 87 are previously examined development history. These are diagnostic tests of how the results change when the evaluation omits related problems or some of the stated obligations. No new human ratings, changes to the gold, sealed access, payment or selection of a production judge. Baseline c37a4dbb.

## Transfer without related problems

Does the transfer advantage of the simple average persist after removing every target task that belongs to a known source family? We expect positive differences in individual-rating normalized ranked probability score (RPS, lower is better) for the six-feature RPS fit minus the average and for the fitted mixture minus the average in both directions. Any nonpositive difference defeats this descriptive claim. A lower endpoint at or below zero in any paired 95% family interval precludes a clear joint win. For context show the corresponding shared-family results, RPS versus fitted Pearson, cross-entropy, total variation and file and rating counts. Use the group table frozen in the November 29 Experiment 02 amendment, all other tasks singleton. Use the original Experiment 87 full-source fits, all transformations and source-only validation unchanged. Reproduce their entire original target scores before restriction. Do not fit on target data. Keep equal file weights and average ratings within file. Resample whole retained target families 10,000 times, seed 20261226, recomputing the file-weighted mean. Show leave-one-family-out ranges. No claims of independent raters, solver identities, new labels or independence across related families beyond this grouping.

## Candidate obligations on a maximum-rated file

Does the seven-answer function from Experiment 88 actually pass the Fibonacci candidate's stated properties on every admitted input? Expect it fails on input 8 even though it passes the isolated reference postcondition and nine examples. Require Lean proofs of admission, failure of a named candidate postcondition and contradiction of a stated example. Separately test the actual ten-answer table from the recorded Gemini 4 Neon proposal on every candidate-admissible natural input. Require a checked proof of all five candidate postcondition clauses and all eleven direct input examples for the translated table. Failure or timeout is unresolved. If this stronger claim fails, separately check whether agreeing with all direct examples forces equal outputs on that domain. The latter is conditional. Pin the saved proposal syntactically and keep any manual translation explicit. No equivalence claim for arbitrary Python, other theorem bundles, optimized versions or complete files. Lean 4.22.0, Experiment 09 Mathlib, no added axioms beyond propext, Quot.sound and Classical.choice.

## Paired intervention on the visible Lean statements

Does showing anonymous examples improve a judge's prediction of human ratings? Use all Experiment 86 slice files on tasks 01, 02, 04, 05, 09, 10, 12, 13, 14, 15, 17, 18, 19 and 23. This fixed group covers ordinary algorithms, numeric and string tasks including all four previously flagged files. The historical sample was selected by rating. The earlier excerpts retained inconsistent proof text. Use a syntax-based extraction with declarations read as data. Retain definition bodies. Mask proofs of named theorems, lemmas and anonymous examples. Remove evaluation commands. Include all candidate examples in one condition and omit them in the other. Both see the same original Python and same reference Lean statements. Use fresh contexts, no historical responses or ratings, no program execution, no training. The prompt must be identical apart from candidate example visibility. Verify extraction before inference. Preserve and report missing cases, including parse failures, without replacing files.

Use Claude Opus 5.5 High in Antigravity 1.6.4 under included usage, at most two concurrent calls and one transport retry per request, 300 seconds per attempt. Stop on resource limit or reserve. No automatic model substitution. Pseudorandomize order with seed 20261226. Hash exact prompts, verify JSON and six probabilities before reading outcomes. Two calls per file including those where no examples occur. Score human observations exactly as above. Primary difference is with minus without examples on files where the prompt changes. Only call improvement if all scheduled pairs complete, the difference is negative and the 95% paired family-bootstrap interval excludes zero. A tie, positive difference or uncertainty crossing zero prevents that claim. Use the same bootstrap convention as above. Report the full panel, identical-input controls and leave-one-family-out ranges separately. Endpoint is agreement with raters, never correctness of a proof. A difference from Experiment 86 cannot identify a causal effect because the new judge sees a reference and the instructions differ.

## Design review before outcome computation

The earlier audit motivates the direction and has already exposed all ratings. Shared task identifiers and the frozen equivalence classes must be checked separately. Resampling files alone understates clustering. Check membership, totals and the earlier metrics before comparison. Keep the old conditions frozen. The solver key is sealed and identities are absent from the rating input. A narrower precondition is compatible with stronger obligations on admitted inputs. The two Fibonacci checks therefore test different implications. Distinguish the hypothetical function from a model proposal. Equal prompts make a negative control for stochastic variation. Log extracted counts and require complete parsing for every shown file. No raw rating vectors or identities in new outputs.

### Implementation checks before the paired calls

The frozen slice contains 30 eligible files on 14 tasks with 71 previously collected ratings. Schedule 60 independent CLI sessions using the same instruction and pseudorandom order. The runner requires one reported turn, one JSON object (optionally fenced) containing a nonempty reason and six finite probabilities within [0,1] summing to one within 0.00001. Normalize accepted rows by the sum. A malformed forecast remains missing. Do not retry it. Check weekly and five-hour balances every six calls with a two-point buffer above the 20% reserve. Each session runs in an empty temporary folder with restricted tool permissions. The CLI reports turns, not a complete tool log or an independent server-side model ID. Use the requested model label accordingly. No external API keys.

For the two secondary metrics, follow Experiment 87. Cross-entropy uses natural logarithms, flooring each forecast cell at one millionth and renormalizing. Total variation is half the absolute difference summed across categories. If missing, show paired available cases and full-denominator bounds using the [0,1] range of the primary loss. The issued prompts contain no human ratings, group assignments or file labels. Use the recorded generator's eligibility and ordering, and match every prompt hash on replay.

Before the first scored call, we corrected a description in the prompt generator. The parser omits theorem, lemma and example proof bodies without adding placeholders. It keeps full definition and instance bodies, including embedded tactics, and removes comments, imports and evaluation commands. All 44 unique Lean files parsed. We verified the displayed statements include both disputed graph examples in the inclusion condition, that the omission condition hides them, and that the two unchanged controls have identical prompt hashes. The model receives text only. No candidate code is executed. The manifest fixes the 60 prompts after this correction.

### Exploratory extension after the table proof, 12-26-2026

The first proof establishes all five clauses on the exact domain. Does the submitted lookup table, translated over the natural numbers, actually agree with the candidate implementation on *every* input, including excluded inputs? We expect extensional equality because the original loop examines only 42 values. Keep all candidate function definitions unchanged. Require checked equality to the original base function at every natural number. Separately test equality to the imperative implementation if feasible. A single input with distinct outputs defeats equality. Failure to prove it leaves the extension unresolved. Allow proof-only repairs in a derived module and document them. Exclude native evaluation axioms and do not infer that an arbitrary Python runtime or the unedited file has been verified.

### Exploratory sensitivity and precision after the main results, 12-26-2026

We have seen all four primary differences. Do they reflect majorities of families, and how many target families must we exclude to erase an advantage? Test whether each contrast stays positive with equal family weights, wins in a strict majority of families and survives any two exclusions. Show failures for any criterion. Enumerate every nonempty subset of the eight or ten held-out families, retaining file weights inside each subset. Compare the enumeration with a separate calculation that drops the largest signed family totals first. Count ties within 1e-12 of zero. Repeat descriptively for the two training objectives and the example intervention. These are dependent subsets of previously selected data and provide no new significance tests.

Experiment 15 asks for a development estimate of variability for fixed judges. Estimate the sample standard deviation of family-mean paired RPS differences for the RPS fit minus fitted Pearson, separately for the two restricted targets. For the historical planning scenarios of a 0.01 half-width and a 0.006 difference at 80% power, calculate normal approximations with two-sided 5% error, including the range after deleting any single family before estimating variation. Check against a zero-variance control and a worked synthetic comparison. The assumed future sample consists of independent equally weighted families with the same variability, fixed fitted judges and comparable within-family ratings. This changes the weighting from the primary analysis. No pooling, recommended size, authorization, claim of power for solver or rater transfer, or new outcome collection.

### Removing individual component judges, 12-26-2026

Two known limitations of the frozen inputs are Argon's failed prompt check and the mixed Opus clients. Does the ordering of the ordinal RPS fit and simple averaging persist if either or both inputs are excluded? All original outcomes are already known. Run a retrospective sensitivity analysis for every nonempty subset of the three existing components. Include Astra alone to remove both issues together. Within each subset compare the simple probability mean with the ordinal RPS fit to the same judges' means and standard deviations. A singleton baseline is that unmodified judge. Retain fitted Pearson, cross-entropy and Brier as comparisons. The mixture code assumes three inputs, so do not extend its conclusion to smaller subsets.

Use the original five source folds, penalties, validation score and tie rule. Reproduce the three-input fit and scores to 1e-10 before interpreting any restriction. Check all optimizer exits, require disjoint task identifiers, and require identical scoring files across methods. Report full target and unseen family target separately, with paired pointwise family intervals. Hypothesis for scrutiny is that the RPS fit loses on every restricted target in both directions. Any nonpositive RPS difference refutes the uniform ordering. An interval spanning zero leaves that comparison unresolved. Report every subset with no winner selection. Two directions and seven subsets have overlapping training or test data. This cannot identify a causal effect of a client, fix the historical prompt check, or establish independent generalization.

### Two checks prompted by independent review, 12-26-2026

First, can the input restriction hide a violation of the actual reference clauses? The recorded proposal returns zero at 11 and the reference permits this. Make a new, analyst-constructed function that returns four at 11 and otherwise agrees with the table. Require checked satisfaction of every admitted candidate postcondition and direct example, and a checked violation of the exact reference postcondition at a reference-admissible input via its guarded primality requirement. A counterexample to the candidate or a missing reference violation defeats the proposed demonstration. Also check the reference's adjacent-value requirement at 10, where a nonzero successor activates its guard. Keep the construction separate from the recorded model response.

Second, do broader family boundaries change the result? Merge minimum and maximum, and group application entitlements with the existing related systems tasks, using only task labels. Repeat the same exact source fits and target exclusion, verifying the original counts and scores before altering the rule. Any nonpositive fitted-minus-average difference defeats the directional claim for that contrast. A pointwise family interval containing zero makes it inconclusive. No new label or target-based refit.

### Reproduction correction before scoring subsets

The three-input replay stopped before the first subset comparison. Directly averaging normalized inputs differed from the cached baseline by up to 0.00000481 per probability on the first target. The pinned Experiment 72 loader floors input cells at 0.001 and renormalizes, then repeats this operation after averaging. Reproduce that exact historical rule for every average of two or three inputs. A singleton retains its original normalized probabilities. Do not relax the replay tolerance. The separate scoring floor for cross-entropy remains 0.000001.

The corrected three-input reference passed in both directions. The first reduced-input fit then stopped because Experiment 78 hard-codes both six-dimensional starting vectors. Use the same family B formulas with one entry per remaining mean and spread. Start Pearson with equal mean weights normalized to unit length, and proper losses with mean weights 0.5. Start all spread weights at zero. Keep the five initial thresholds, fitted Pearson transformation, training-only standardization, optimizer, validation and penalty grid unchanged. Repeat the full three-input agreement test.

## Replay from the repository root

Use Python 3.11.6, NumPy 2.2.6, SciPy 1.16.3, scikit-learn 1.8.0rc1 and Matplotlib 3.10.7. The checked environment used the Experiment 09 packet's prebuilt Mathlib at revision `79e94a093aff4a60fb1b1f92d9681e407124c2ca` with Lean 4.22.0. The checker from agents-config revision `89ba19d4` is pinned in the proof receipts by SHA-256. The code checks the pinned source declarations separately from the derived modules.

The protocol was committed at [00ffcf43](https://github.com/brando90/trustworthy-theorem-judges/commit/00ffcf43), the call schedule at [73424e44](https://github.com/brando90/trustworthy-theorem-judges/commit/73424e44) and the paired scorer at [4a6dfecf](https://github.com/brando90/trustworthy-theorem-judges/commit/4a6dfecf). Follow-ups after seeing primary results are exploratory. These commands operate on the saved forecasts. No model or network calls are needed with dependencies and the packet build in place. Use a clean copy because several scripts rewrite the tracked receipts.

```bash
set -e
E=experiments/archive/89_test_judge_transfer_to_unseen_task_families_and_effect_of_lean_examples_start_26Dec2026_end_26Dec2026
packet=$(echo experiments/09_*/rating_task_packet/main_rating_task)
checker="$HOME/agents-config/skills/proof-lean-numeric/scripts/lean_check.py"
work=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 LEAN_NUM_THREADS=2
python3 -B "$E/family.py"
python3 -B "$E/exclude_judges.py"
python3 -B "$E/regroup.py" > "$work/regroup.json"
cmp "$work/regroup.json" "$E/regroup.json"
python3 -B "$E/audit_records.py"
python3 -B "$E/mask.py" --packet-build "$packet" --output "$work"
cmp "$work/mask_audit.json" "$E/mask_audit.json"
python3 -B "$E/visibility.py" "$work/masked.json"
python3 -B "$E/score_visibility.py" "$work/masked.json"
python3 -B "$E/check_fibonacci.py" --packet "$packet" --checker "$checker"
python3 -B "$E/check_fibonacci_equivalence.py" --packet "$packet" --checker "$checker" --emit "$work/all.lean"
python3 -B "$E/check_fibonacci_boundary.py" --packet "$packet" --checker "$checker"
python3 -B "$E/make_replication.py" --equivalence "$work/all.lean" "$work/replication.zip"
unzip -q "$work/replication.zip" -d "$work/kit"
python3 -B "$work/kit/reproduce.py" --lean "$packet"
python3 -B "$work/kit/family_sensitivity.py" > "$work/sensitivity.json"
cmp "$work/sensitivity.json" "$E/sensitivity.json"
git diff --exit-code -- "$E"
```

The ZIP contains a claim map, aggregate summaries and paired differences, two Python scripts and a Lean module. The module uses a renamed namespace and removes identifying comment references. The source scripts retain the exact original pins. No raw participant rows enter the ZIP. Four single-file families expose one loss difference each, so external linkage is possible. Keep the ZIP within the review audience.
