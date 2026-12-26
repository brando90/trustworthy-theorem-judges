# Do specification judges transfer across human cohorts and beat matched controls? (12-25-2026)

**Doc link:** [Dated Google Doc](https://docs.google.com/document/d/14uoOveZJL9APjlaxditBYsKu1pY8HnhgqHN4nRoxVjw/edit) · [GitHub](https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/87_compare_specification_judges_across_human_cohorts_and_matched_witness_controls_start_25Dec2026_end_25Dec2026/results.md)

**Status:** COMPLETE
**Last updated:** 12-25-2026 20:07 CST

The unfitted average of three judges had lower ranked probability score (RPS) than every fitted alternative in both transfer directions. The largest gap came from fitting older ratings and predicting newer ones. A simpler fitted mixture reduced this loss but still fell short of averaging. These are two previously examined cohorts, with 25 target tasks each. They do not establish generalization to new raters or solvers.

| Phase | State | Evidence |
| --- | --- | --- |
| Plan and independent review | DONE | [Plan at 8f09e17e](https://github.com/brando90/trustworthy-theorem-judges/commit/8f09e17e), [decisions at 65919d28](https://github.com/brando90/trustworthy-theorem-judges/commit/65919d28). Antigravity advised holding the manuscript. |
| Transfer and matched controls | DONE | [Initial analyses at 941a6553](https://github.com/brando90/trustworthy-theorem-judges/commit/941a6553). Neither substantive robustness criterion passed. |
| Sensitivity and reproduction | DONE | Post hoc means-only and mixture fits. Both runs produced identical [aggregate output](summary.json) and preserved all primary estimates. |

## Cohort transfer

The older cohort contains 75 files and 195 ratings, the newer one 100 files and 254 ratings. Their equally weighted mean file ratings were 2.63 and 4.58. Both use a 0–5 scale. Lower RPS is better. Differences below subtract the second method from the first on identical files.

| Difference | Older training → newer target, 95% interval | Newer training → older target, 95% interval |
| --- | --- | --- |
| Six-feature RPS fit minus unfitted average | +0.3651 [0.3206, 0.4066] | +0.0377 [0.0200, 0.0586] |
| Six-feature RPS fit minus fitted Pearson | −0.0060 [−0.0105, −0.0015] | +0.0082 [−0.0106, 0.0329] |
| Means only minus average, post hoc | +0.0326 [0.0223, 0.0442] | +0.0158 [0.0075, 0.0264] |
| Fitted mixture minus average, post hoc | +0.0164 [0.0102, 0.0226] | +0.0095 [0.0033, 0.0159] |

The six-feature RPS fit predicted 2.13 on average for the newer cohort, 2.45 points below its human mean. The unfitted average predicted 4.44. Removing all three spread features changed RPS from 0.3974 to 0.0650. This sensitivity implicates the choice of features and fitted model, without identifying a causal mechanism. Dropping any one target task kept the six-feature excess loss positive (0.3588–0.3755 and 0.0322–0.0397). The original contrasts against the average gave two-sided task sign-flip p ≈ 0.0001 in both directions. The fitted Pearson contrasts gave p = 0.0191 and 0.5166. Neither the observed point ordering nor a confidence interval crossing zero establishes equivalence.

## Identical files and ratings

Two Opus 5.5 configurations scored the same 40 files, 98 ratings and 21 tasks. The full-file configuration saw gold and candidate Lean including proofs, Python and the detailed rubric. The witness configuration saw Python and candidate signatures without proof bodies or human gold. The full-file configuration scored 0.0438 against 0.0820. Its paired difference was −0.0383 [−0.0694, −0.0084], p = 0.0393. Removing every file from three previously identified sorting tasks left 35 files, 84 ratings and 18 tasks. The difference was −0.0318 [−0.0638, 0.0019], p = 0.1727. The second interval includes zero. These samples were chosen by rating and the harness, rubric, and prompt also changed. The contrast cannot isolate the value of gold alone.

At the highest rating, the Python disagreement check removed **0 flags in 60 model–file decisions**. Raw and checked counts were 0/20 for Opus, 1/20 for Neon and 1/20 for Carbon. On the 25 files common to the earlier truncated study and this one, the raw counts among nine highest-rated files changed from 1 to 0 for Opus and stayed at 1 for Neon. We cannot credit a change across studies to the filter.

| Model | Lower-rated raw | After check | Named symbol required | After check excluding three tasks | Undefined draws out of 10,000 |
| --- | --- | --- | --- | --- | --- |
| Opus 5.5 | 4/20 | 3/20 | 1/20 | 0/15 | 395 |
| Gemini 4 Neon | 4/20 | 3/20 | 1/20 | 0/15 | 105 |
| Gemini 4 Carbon | 3/19 | 3/19 | 3/19 | 0/14 | 121 |

All three flagged the same three sorting files. One Carbon request timed out. The flagged-versus-unflagged bootstrap excludes draws missing a group, so its intervals condition on both groups existing. A low rating is a proxy. Python disagreement does not establish that the wrong program satisfies the Lean specification.

## Seeded agreement audit

Across 40 scalar and 30 structured tasks, three models per bank produced 420 checked witnesses on 140 distinct seeded defects. There were 0 flags on 210 model–rewrite pairs. Thresholding the aligned text scores at 0.5 reproduced all 630 binary decisions. Both binary losses are zero. This was expected from the published ceiling. Certification provides inspectable evidence without correcting a text error here. Failure to produce a witness would leave the case unresolved. We reused verification receipts and did not rerun the banks.

## Complete metric panel

CE is cross-entropy in nats with a 0.000001 floor and renormalization. TVD is total variation distance from the file's empirical distribution. Correlations use predicted and human means. Bias is predicted minus human mean and MAE is mean absolute error. Dashes mark undefined correlations. The task-excluded mean varies mechanically with the task excluded. A source histogram is constant. The two bottom subsets reuse newer files and the earlier Experiment 86 rating snapshot.

| Target | Forecast | RPS | CE | TVD | Pearson | Spearman | Kendall | Mean | Bias | MAE |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| New | Unfitted average | 0.0323 | 0.5255 | 0.2368 | 0.9327 | 0.6690 | 0.5497 | 4.4423 | -0.1361 | 0.2700 |
| New | Source histogram | 0.2589 | 1.8667 | 0.7805 | --- | --- | --- | 2.6267 | -1.9517 | 2.0426 |
| New | Fixed-scale Pearson | 0.4076 | 4.4574 | 0.9291 | 0.4855 | 0.3367 | 0.2633 | 2.0433 | -2.5350 | 2.5433 |
| New | Fitted Pearson | 0.4034 | 3.6950 | 0.9193 | 0.4827 | 0.3368 | 0.2633 | 2.1164 | -2.4620 | 2.4719 |
| New | Six features, RPS | 0.3974 | 3.3941 | 0.9094 | 0.4767 | 0.2280 | 0.1799 | 2.1283 | -2.4501 | 2.4581 |
| New | Six features, CE | 0.4487 | 4.6369 | 0.9347 | 0.3426 | 0.2348 | 0.1834 | 1.9178 | -2.6606 | 2.6702 |
| New | Six features, Brier | 0.4207 | 3.8488 | 0.9221 | 0.3496 | 0.2943 | 0.2279 | 2.0286 | -2.5497 | 2.5622 |
| New | Means only | 0.0650 | 0.8490 | 0.4190 | 0.8640 | 0.5729 | 0.4692 | 4.0182 | -0.5601 | 0.6058 |
| New | Fitted mixture | 0.0487 | 0.7025 | 0.3480 | 0.9190 | 0.6143 | 0.5026 | 4.0967 | -0.4817 | 0.5211 |
| Old | Unfitted average | 0.1389 | 1.6460 | 0.5016 | 0.7226 | 0.6971 | 0.5437 | 2.9671 | 0.3404 | 0.8221 |
| Old | Source histogram | 0.3649 | 4.0429 | 0.7838 | --- | --- | --- | 4.5783 | 1.9517 | 2.0304 |
| Old | Fixed-scale Pearson | 0.2066 | 2.5518 | 0.5969 | 0.6356 | 0.6147 | 0.4778 | 1.4555 | -1.1711 | 1.2390 |
| Old | Fitted Pearson | 0.1683 | 2.2901 | 0.5596 | 0.7343 | 0.6958 | 0.5303 | 3.1865 | 0.5599 | 0.9853 |
| Old | Six features, RPS | 0.1766 | 2.3172 | 0.5384 | 0.6441 | 0.6482 | 0.4819 | 3.0337 | 0.4070 | 1.0060 |
| Old | Six features, CE | 0.1859 | 2.4829 | 0.5564 | 0.6331 | 0.6364 | 0.4723 | 3.0360 | 0.4094 | 1.0529 |
| Old | Six features, Brier | 0.1726 | 2.4154 | 0.5297 | 0.6291 | 0.6331 | 0.4678 | 2.9953 | 0.3686 | 0.9833 |
| Old | Means only | 0.1546 | 2.1284 | 0.5216 | 0.7025 | 0.6959 | 0.5414 | 3.0567 | 0.4300 | 0.8964 |
| Old | Fitted mixture | 0.1484 | 1.8648 | 0.5081 | 0.7381 | 0.7026 | 0.5481 | 3.0907 | 0.4640 | 0.8529 |
| All 40 | Full files with gold | 0.0438 | 0.6974 | 0.3352 | 0.9398 | 0.8529 | 0.7391 | 4.0272 | -0.1477 | 0.3596 |
| All 40 | Candidate signatures | 0.0820 | 1.0793 | 0.4380 | 0.7725 | 0.5434 | 0.4317 | 4.3885 | 0.2135 | 0.5888 |
| All 40 | Task-excluded mean | 0.1189 | 1.3337 | 0.5585 | -0.7062 | -0.6804 | -0.5734 | 4.1799 | 0.0049 | 0.8902 |
| Other 35 | Full files with gold | 0.0431 | 0.6787 | 0.3411 | 0.8377 | 0.7947 | 0.6729 | 4.2677 | -0.1704 | 0.3873 |
| Other 35 | Candidate signatures | 0.0749 | 1.0066 | 0.4200 | 0.3380 | 0.4457 | 0.3466 | 4.5654 | 0.1273 | 0.5563 |
| Other 35 | Task-excluded mean | 0.0831 | 1.0067 | 0.4956 | -0.7177 | -0.6800 | -0.5899 | 4.4535 | 0.0154 | 0.6710 |

## Methods and reproduction

Run [analyze.py](analyze.py) as specified in the [plan](README.md). The [input manifest](inputs.sha256) pins the public source files. The analysis verifies the 100 candidate and Python hashes, unique successful calls, full stratum totals, source-only task splits, hand-scored RPS examples, a blank input, a tiny fit and the historical constant. An initial parser used the wrong name for the highest stratum. We corrected it to high_5 and added denominator checks before reporting. The rating-level score adds within-file uncertainty to the histogram distance used in Experiment 86. Paired differences on the same ratings are invariant to this term.

The [original pooled judge study](../../50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/results.md) supplied cached forecasts from Antigravity with Gemini 4 Argon High and Claude Opus 5.5 High, Claude Code with Opus 5.5, and Codex with GPT-6 Astra High. On the matched full-file comparison 37 Opus calls used Antigravity and three used Claude Code. Experiment 86 used Claude Code with Opus and Antigravity with Neon and Carbon High. The seeded audit used Opus, Neon and Astra on scalar tasks and Opus, Neon and Carbon on structured tasks. We relied on the recorded model settings. No new judge calls or paid inference.

The two directions used identical five-fold partitions across methods within each training cohort. All 416 optimizer calls reported success. Selection used only source-task validation scores. Matching penalties does not guarantee equally effective regularization for Pearson. We resampled whole target tasks with replacement 10,000 times, retaining equal file weights, and flipped task differences 10,000 times under the symmetry null (seed 2026122587). Intervals are percentile intervals conditional on these fits, forecasts and raters. No multiplicity correction, new human sample or model repeat was used. The [aggregate output](summary.json) includes validation scores, all contrasts, attempt counts and exact denominators.

**TLDR-end:** [trustworthy-theorem-judges: matched controls] The average transferred best on both observed cohorts. The apparent advantage on 40 natural files weakened after excluding three tasks. These results do not establish human parity.
