# Family separation and Lean examples (12-26-2026)

**Status:** RUNNING (started 12-26-2026 11:39 CST)

**Last updated:** 12-26-2026 12:01 CST

| Phase | Status | Record |
| --- | --- | --- |
| Protocol | DONE | [Questions, falsifiers and scope](README.md) |
| Unseen families | DONE | [Paired family comparisons](family.json) |
| Candidate obligations | DONE | [Exact input domain and table](fibonacci.json) |
| Example visibility | DONE | [60 returned forecasts](forecasts.jsonl) on 30 files |

## Does the average still win on families absent from training?

Yes, for both specified fits and both transfer directions on this historical panel. We reproduced the 374 recorded floating-point values from Experiment 87 exactly, including the original target scores. All 416 optimizer calls succeeded. The amendment groups the 50 tasks into 25 families. Seven occur in both cohorts. Removing them from the targets leaves 67 files with 177 ratings. The three-judge average uses existing Argon, Opus and Astra probabilities. Lower individual-rating ranked probability score (RPS) is better. We averaged ratings within file and weighted files equally.

| Source → target | Families / tasks / files / ratings | Average RPS | Six-feature RPS fit minus average | Fitted mixture minus average |
| --- | --- | ---: | ---: | ---: |
| Older → newer | 10 / 10 / 40 / 102 | 0.03409 | +0.37907 [0.31384, 0.43548] | +0.01662 [0.00514, 0.02795] |
| Newer → older | 8 / 9 / 27 / 75 | 0.12289 | +0.02657 [0.00738, 0.05464] | +0.00978 [0.00126, 0.01991] |

All four paired pointwise 95% percentile intervals exclude zero. Each uses 10,000 draws of whole retained target families, holding the trained models fixed. Every deletion of one target family preserves the four signs. There are only eight or ten independent resampling units per direction under the historical grouping. On shared families the mixture interval in the reverse direction includes zero. The two-sided intervals for RPS minus fitted Pearson on the unseen families are −0.00474 [−0.01209, 0.00310] and −0.00404 [−0.01971, 0.01360]. They do not distinguish these training objectives.

Task-family separation is relative to the source fit. Both panels have been examined before. These data cannot establish disjoint solver identities, disjoint raters or transfer to a new human study. The complete score panel includes cross-entropy and total variation alongside RPS. Use [family.py](family.py) to reproduce the estimates.

## One implementation passes the candidate and still disagrees with the source

On the Fibonacci file rated five twice, Lean 4.22.0 proves the candidate accepts exactly the inputs 1 through 10. We parsed the literal dictionary and fallback in the stored Gemini 4 Neon High proposal as data and checked its natural-number translation against the candidate. The table satisfies all five postcondition clauses on every admitted input and all eleven direct examples including zero. At 11 the table returns zero. The Python receipt records 2,971,215,073. Input 11 is excluded from the candidate's domain.

In the other direction, Experiment 88's seven-answer construction passes the isolated reference postcondition and all nine base-function examples. It fails the candidate's primality and lower-bound requirements and a direct example at the admitted input 8. The candidate thus excludes a reference input yet rejects a concrete behavior the reference subset permits. Neither human rating was changed. This is a targeted case, without a prevalence estimate.

The [checker](check_fibonacci.py) binds the exact table, fallback, precondition, five clauses, direct examples, and previous control to the [Lean source](FibonacciTables.lean). The [axiom report](fibonacci_checker.json) covers five claims. The check excludes unrelated helpers and does not certify Python semantics or the entire original file.

### Exploratory extension checked twice

The [extended checker](check_fibonacci_equivalence.py) reproduced the two implementations and the supporting definitions verbatim. On a derived copy it replaced only a failing proof step at lines 294–296. The original file was untouched. Lean proves equality to the translated proposal on every natural number, for both the functional and imperative implementation. At zero all return one. At one through ten all return the corresponding prime Fibonacci value. Above ten all return zero. All [13 checked declarations](fibonacci_equivalence_checker.json) passed with standard axioms, including the five earlier checks. The [generated module hash](fibonacci_equivalence.json) and checker outputs matched across two independent builds. The gap at 11 is in the input obligation. Zero is permitted by the isolated reference postcondition.

### Correction to historical request counts

The [audit](records.json) found 124 saved records for 120 distinct model–file pairs in Experiment 86. The 119 successes have one-based attempt counters summing to 145. Five failure records have no counter. Experiment 88 used the word attempts for saved records. We corrected the text and retained its original machine-readable receipt. This has no effect on any forecast, score or comparison.

## Does showing the examples improve forecasts of human ratings?

We did not establish improvement or harm. All 60 scheduled calls returned valid probabilities on the first attempt. The 28 changed pairs have 66 ratings across 13 tasks and 11 families. Showing the examples reduced error on 15 files, raised it on 12 and tied on one. Larger losses outweighed the more frequent wins. Our decision rule required a negative upper endpoint for improvement. The observed interval crosses zero.

| Files | With examples RPS | Without examples RPS | Paired difference [95% interval] |
| --- | ---: | ---: | ---: |
| 28 changed prompts, primary | 0.07472 | 0.06531 | +0.00941 [−0.00192, 0.02098] |
| 2 identical prompts, one family | 0.03803 | 0.03219 | +0.00584, no interval |
| All 30, 71 historical ratings | 0.07227 | 0.06310 | +0.00917 [−0.00114, 0.02034] |

On changed prompts the leave-one-family-out range was +0.00561 to +0.01141. With and without examples respectively, cross-entropy was 1.0430 and 0.9630 nats and mean total variation was 0.4537 and 0.4374. The mean absolute change in expected rating was 0.154 on changed inputs and 0.123 on the controls. Two controls in a single family cannot identify the distribution of run-to-run variation. Intervals use 10,000 paired family draws conditional on the observed calls. See [full results](visibility.json) and [scorer](score_visibility.py).

We requested Claude Opus 5.5 High via Antigravity 1.6.4 under included usage. Each call reported one turn. There was no separate server model ID or complete tool trace. All 30 candidates and 14 references parsed as syntax. The candidate text contained 819 theorem declarations, 94 lemmas and 827 examples before masking. We kept the Python source and reference constant and varied only candidate examples. We removed theorem, lemma and example proofs. Definitions and instances retained their bodies including embedded tactics. The [syntax audit](mask_audit.json) and [60 prompt hashes](manifest.json) reproduced byte-for-byte. No inference is required for replay.

The new test predicts ratings with a reference on a historical rating-selected sample. It cannot explain prior reference-free witness flags. As a qualitative check, on the Fibonacci file both responses noted the bounded precondition yet assigned 0.50 or 0.55 probability to a rating of five. A judge can anticipate full credit even while identifying the gap.

**TLDR-end:** [trustworthy-theorem-judges: test the remaining claims and reassess ICML readiness] The historical average wins. Lean proves an excluded input. The paired trial does not establish improvement from showing examples.
