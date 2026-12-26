# A top-rated formal specification can miss a required guarantee (12-26-2026)

**Status:** DONE for Experiment 89. Submission remains on hold.

**Last updated:** 12-26-2026 12:24 CST

[Google Doc](https://docs.google.com/document/d/1OkpusNl_TwsebkHRStoHYm6lY4DKwp1WF9dfY7SVqQM/edit) · [13-page paper](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/00_main.pdf) · [49-page extended evidence](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/00_main_supplementary.pdf) · [Technical report](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/mega_tech_report/mega_tech_report.pdf)

**Decision.** Hold submission. The strongest finding is a checked failure of implication in a specification that two raters gave five out of five. One altered output beyond its domain breaks a required guarantee *inside* its domain. We have a specific example, no estimate of how frequently judges or humans miss this failure, and no independent test of a judge on fresh ratings.

| Phase | Status | Record |
| --- | --- | --- |
| Protocol | DONE | [Questions, falsifiers and scope](README.md) |
| Unseen families | DONE | [Paired family comparisons](family.json) |
| Candidate obligations | DONE | [Exact input domain and table](fibonacci.json) |
| Example visibility | DONE | [60 returned forecasts](forecasts.jsonl) on 30 files |

## What the candidate allows at the boundary

The original model proposal returns zero at 11. Separately, following independent review, we constructed a function that returns **four at 11** and agrees with the proposal everywhere else. Lean 4.22.0 proves that it satisfies all five extracted candidate clauses for every admitted input and all eleven direct examples. It violates the reference twice.

* At 11 the reference admits the input and demands a prime whenever the answer is nonzero. Four is composite.
* At 10 both specifications admit the input. The reference requires the output to increase whenever the next value is nonzero. The altered function would need to satisfy 433,494,437 < 4.

The [Lean construction](FibonacciBoundary.lean), [source checks](check_fibonacci_boundary.py), [15 verified declarations](fibonacci_boundary_checker.json) and [scope](fibonacci_boundary.json) distinguish this construction from the model output and the full file. Six deliberate changes failed source validation. No additional model discovered this example. We did not change the original specifications, programs or ratings.

## Does the average still win on families absent from training?

Yes, for both specified fits and both transfer directions on this historical panel. We reproduced the 374 recorded floating-point values from Experiment 87 exactly, including the original target scores. All 416 optimizer calls succeeded. The amendment groups the 50 tasks into 25 families. Seven occur in both cohorts. Removing them from the targets leaves 67 files with 177 ratings. The three-judge average uses existing Argon, Opus and Astra probabilities. Lower individual-rating ranked probability score (RPS) is better. We averaged ratings within file and weighted files equally.

| Source → target | Families / tasks / files / ratings | Average RPS | Six-feature RPS fit minus average | Fitted mixture minus average |
| --- | --- | ---: | ---: | ---: |
| Older → newer | 10 / 10 / 40 / 102 | 0.03409 | +0.37907 [0.31384, 0.43548] | +0.01662 [0.00514, 0.02795] |
| Newer → older | 8 / 9 / 27 / 75 | 0.12289 | +0.02657 [0.00738, 0.05464] | +0.00978 [0.00126, 0.01991] |

All four paired pointwise 95% percentile intervals exclude zero. Each uses 10,000 draws of whole retained target families, holding the trained models fixed. Every deletion of one target family preserves the four signs. There are only eight or ten resampling units per direction under the historical grouping. On shared families the mixture interval in the reverse direction includes zero. The two-sided intervals for RPS minus fitted Pearson on the unseen families are −0.00474 [−0.01209, 0.00310] and −0.00404 [−0.01971, 0.01360]. They do not distinguish these training objectives.

Task-family separation is relative to the source fit. Both panels have been examined before. Earlier raters’ explanations informed the forecast prompt. This prior exposure affects reverse transfer even though selection uses only source scores. These data cannot establish disjoint solver identities, disjoint raters or transfer to a new human study. The complete score panel includes cross-entropy and total variation alongside RPS. Use [family.py](family.py) to reproduce the estimates.

### How robust is the ordering?

[Every nonempty subset](sensitivity.json) of the original target families was checked. Averaging beats the six-feature fit on 10/10 newer and 7/8 older families. It beats the fitted mixture on 8/10 and 6/8. Equal family weighting preserves all four overall signs and so does deleting any two families. With the source fits held fixed, no nonempty subset of newer families erases the advantage over the six-feature fit. The minimum numbers of exclusions for the other comparisons are six for the newer mixture, six for the older six-feature fit and four for the older mixture. Subsets overlap and are not independent replications.

The [broader grouping](regroup.json) combines minimum with maximum and groups application entitlements with the related systems tasks. It leaves 23 families of which eight overlap. We reproduced all 288 original numeric comparisons to within 9 × 10⁻¹⁶. All four point differences still favor the average, but the older-target mixture interval crosses zero.

| Target under broader grouping | Families / tasks / files / ratings | RPS fit minus average | Mixture minus average |
| --- | --- | ---: | ---: |
| Newer | 8 / 8 / 32 / 78 | +0.35979 [0.28550, 0.42749] | +0.01694 [0.00268, 0.03031] |
| Older | 7 / 8 / 24 / 69 | +0.02428 [0.00469, 0.05671] | +0.00714 [−0.00079, 0.01673] |

### Do the judge inputs explain the result?

Argon missed a historical label-in-prompt check (r = 0.622 against 0.99 required). Opus had 165 Antigravity and ten Claude CLI forecasts. We repeated source-only validation on all seven subsets. A singleton retains its original forecast. For two or more judges the historical loader floors cells at 0.001 and renormalizes before and after averaging. The ordinal model uses each available mean and standard deviation. The [complete output](excluded_judges.json) includes the full target, target families absent from training, four objectives, validation choices and all optimizer statuses. These are overlapping comparisons with pointwise intervals.

| Forecast inputs | Ordinal RPS fit minus unfitted on newer families | Same difference on older families |
| --- | ---: | ---: |
| Argon, Opus, Astra | +0.37907 [0.31384, 0.43548] | +0.02657 [0.00738, 0.05464] |
| Argon, Opus | +0.31428 [0.25885, 0.36387] | +0.01784 [0.00782, 0.02908] |
| Argon, Astra | +0.23504 [0.16207, 0.30543] | +0.00771 [-0.01321, 0.03494] |
| Opus, Astra | +0.30295 [0.24525, 0.35399] | +0.03005 [0.01337, 0.05079] |
| Argon | +0.21058 [0.14753, 0.27335] | +0.01179 [0.00225, 0.02045] |
| Opus | +0.31482 [0.26140, 0.36236] | +0.02791 [0.00985, 0.04925] |
| Astra | +0.08915 [0.05153, 0.12392] | +0.00511 [-0.00567, 0.01484] |

All 1,820 optimizer calls in the subset test reported success. Three-input predictions and validation scores matched the historical run within 10⁻¹⁰. Two full executions matched byte-for-byte. All 14 point differences on family-restricted targets were positive. The two older-target comparisons with Astra alone or Astra plus Argon remain inconclusive. Removing both problematic inputs leaves Astra alone. These runs cannot fix historical harness issues or identify their causal effect.

### What would an independent comparison need?

For the Experiment 15 planning scenarios, the RPS fit minus fitted Pearson varies across families with sample standard deviations 0.01289 and 0.02812, and one older-family deletion can reverse the ordering. With equally weighted independent families and comparable within-family noise, a normal approximation for a 95% half-width of 0.01 gives 7 or 31 families. For 80% power to detect a difference of 0.006 at two-sided 5% size it gives 37 or 173. Omitting one family before estimating variability moves the latter estimates to 23–41 and 51–202. These are sensitivity scenarios conditional on fixed judges and small development samples. They are unsuitable as a recruitment target without choosing a meaningful effect and how to sample solvers and raters.

## One implementation passes the candidate and still disagrees with the source

On the Fibonacci file rated five twice, Lean 4.22.0 proves the candidate accepts exactly the inputs 1 through 10. We parsed the literal dictionary and fallback in the stored Gemini 4 Neon High proposal as data and checked its natural-number translation against the candidate. The table satisfies all five postcondition clauses on every admitted input and all eleven direct examples including zero. At 11 the table returns zero. The Python receipt records 2,971,215,073. Input 11 is excluded from the candidate's domain.

In the other direction, Experiment 88's seven-answer construction passes the isolated reference postcondition and all nine base-function examples. It fails the candidate's primality and lower-bound requirements and a direct example at the admitted input 8. The candidate thus excludes a reference input yet rejects a concrete behavior the reference subset permits. Neither human rating was changed. This is a targeted case, without a prevalence estimate.

The [checker](check_fibonacci.py) binds the exact table, fallback, precondition, five clauses, direct examples, and previous control to the [Lean source](FibonacciTables.lean). The [axiom report](fibonacci_checker.json) covers five claims. The check excludes unrelated helpers and does not certify Python semantics or the entire original file.

### Exploratory extension checked twice

The [extended checker](check_fibonacci_equivalence.py) reproduced the two implementations and the supporting definitions verbatim. On a derived copy it replaced only a failing proof step at lines 294–296. The original file was untouched. Lean proves equality to the translated proposal on every natural number, for both the functional and imperative implementation. At zero all return one. At one through ten all return the corresponding prime Fibonacci value. Above ten all return zero. All [13 checked declarations](fibonacci_equivalence_checker.json) passed with standard axioms, including the five earlier checks. The [generated module hash](fibonacci_equivalence.json) and checker outputs matched across two independent builds. The gap at 11 is in the input obligation. Zero is permitted by the isolated reference postcondition.

### Correction to historical request counts

The [audit](records.json) found 124 saved records for 120 distinct model–file pairs in Experiment 86. The 119 successes have one-based attempt counters summing to 145. Five failure records have no counter and exhaust three attempts each under the pinned runner. This implies 160 command-line attempts, 72 Opus, 48 Carbon and 40 Neon. The number of backend invocations is unknown. Experiment 88 used the word attempts for saved records. We corrected the text and retained its original machine-readable receipt. This has no effect on any forecast, score or comparison.

## Does showing the examples improve forecasts of human ratings?

We did not establish improvement or harm. All 60 scheduled calls returned valid probabilities on the first attempt. The 28 changed pairs have 66 ratings across 13 tasks and 11 families. Showing the examples reduced error on 15 files, raised it on 12 and tied on one. Larger losses outweighed the more frequent wins. Our decision rule required a negative upper endpoint for improvement. The observed interval crosses zero.

| Files | With examples RPS | Without examples RPS | Paired difference [95% interval] |
| --- | ---: | ---: | ---: |
| 28 changed prompts, primary | 0.07472 | 0.06531 | +0.00941 [−0.00192, 0.02098] |
| 2 identical prompts, one family | 0.03803 | 0.03219 | +0.00584, no interval |
| All 30, 71 historical ratings | 0.07227 | 0.06310 | +0.00917 [−0.00114, 0.02034] |

On changed prompts the leave-one-family-out range was +0.00561 to +0.01141. With and without examples respectively, cross-entropy was 1.0430 and 0.9630 nats and mean total variation was 0.4537 and 0.4374. The mean absolute change in expected rating was 0.154 on changed inputs and 0.123 on the controls. Two controls in a single family cannot identify the distribution of run-to-run variation. Intervals use 10,000 paired family draws conditional on the observed calls. See [full results](visibility.json) and [scorer](score_visibility.py).

We requested Claude Opus 5.5 High via Antigravity 1.6.4 under included usage. Each call reported one turn. There was no separate server model ID or complete tool trace. All 30 candidates and 14 references parsed as syntax. The candidate text contained 819 theorem declarations, 94 lemmas and 827 examples before masking. We kept the Python source and reference constant and varied only candidate examples. The 60 calls used 58 distinct prompts. Both arms retained 216 reference examples and 136 assertion lines across the distinct Python sources. A removed median declaration quantified over arbitrary lists. Omitting anonymous declarations also changes prompt length. We removed theorem, lemma and example proofs. Definitions and instances retained their bodies including embedded tactics. The [syntax audit](mask_audit.json) and [60 prompt hashes](manifest.json) reproduced byte-for-byte. No inference is required for replay.

The new test predicts ratings with a reference on a historical rating-selected sample. It cannot explain prior reference-free witness flags. As a qualitative check, on the Fibonacci file both responses noted the bounded precondition yet assigned 0.50 or 0.55 probability to a rating of five. A judge can anticipate full credit even while identifying the gap.

## Independent review, reproduction and limits

On 12-26-2026, one fresh codexd-vals review requested GPT-6.3 Astra with ultra effort on [1f957119](https://github.com/brando90/trustworthy-theorem-judges/commit/1f957119). It checked all 54 partitioned metrics, the 58 prompt hashes, source selection, Fibonacci arithmetic and proof reconstruction. The reviewer advised a weak reject today. It proposed the counterexample at 11 and the broader grouping. We implemented both, corrected the historical retry counts and disclosure scope, made prompt exposure explicit and removed a claim treating flags on top-rated files as false alarms. This is **1 model, 1 stage**. Later checks were deterministic. The reviewer has not endorsed the revised manuscript. Earlier Antigravity feedback covers an earlier draft.

The [protocol and exact replay commands](README.md) give the source history. The limited replication ZIP was generated twice with matching SHA-256 `3ae96281ffdd81e2a1a489c22e5a24c4fe5baf5e157ad5e8a49fea8e18bd6c44`. We extracted it into a fresh directory, reconstructed the paired comparisons and checked 23 declarations using the pinned Lean build. Four visibility families have a single file. Their paired differences could be linkable despite removal of identifiers. The ZIP is for restricted review and omits raw labels, fitting, model execution, masking, translation checks, follow-up subgroup analyses and most earlier studies. The project source contains the larger replay. No claim of a complete anonymous release.

The human protocol required localized AI assistance for newer ratings and a personal final comparison. Earlier disclosures vary. The public Experiment 09 preparation and form records and Experiment 02 amendment do not establish compensation, consent for every intended reuse or oversight across the two cohorts. Those points need author verification. The [independent study conditions](../../02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md), the separate collection authorization and the two historical prompt and harness checks remain open. No new ratings, sealed access, paid API usage or participant contact. No paper was submitted.

**TLDR-end:** [trustworthy-theorem-judges: test the remaining claims and reassess ICML readiness] One checked boundary failure, 60 new forecasts and two directions of historical transfer. Hold submission.
