# Does the transfer penalty survive matching training family identities? (12-30-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/95_swap_training_cohorts_within_seven_shared_families_start_30Dec2026/PREREG.md>

**TLDR:** Swap the cohort supplying examples for each of the same seven training families. Evaluate all 128 choices on the other 18 families. This separate diagnostic was designed after Experiment 94, before any of these swaps, fits or tests.

## Evidence boundary

As of 12-30-2026, Experiment 94 found a transfer penalty with equal counts but potentially different family identities. Its ordinal fits often failed to converge. We choose the distributional recipe here because every one of its fits converged. This is a data-informed follow-up on opened files, with no new subjects and no change to the previous design, claims, tests or the two frozen production judges. It cannot confirm a prospective gain. The family match is as coarse as the dated grouping. Task, rating density, solver, harness and person can still differ inside families.

## Inputs and interventions

Revision e5166d1f. Reuse the immutable Experiment 94 fit.py load() definitions for the same 175 files and 445 ratings, pinned inputs, historical features, average of three judges and 25-family map. No new prompts (empty list), generative variants, calls, decoding, synthetic ratings or recruitment. The original cached Astra, Opus and Argon inputs, exact prompts, inference settings and known client issues are inherited from Experiment 28 unchanged. No reserved pool or later rating. One CPU thread, no GPU or paid service.

Take the sorted intersection of the two cohorts' family sets (seven groups) as the only training pool. All other families are evaluation only (eight older, ten newer). Assert a complete disjoint partition. Retain all files and all numeric ratings within these 18 target families. For draws 0 through 19 use NumPy default_rng([951230, draw]). For each shared family in sorted order, old then new, sample uniformly one task from sorted distinct task IDs and three files from that task's sorted item IDs without replacement. Keep all ratings for those files. Hold these 14 blocks fixed across all 128 source assignments per draw. Bit j (least significant first) selects the newer block for shared family j if set. Fit on the 21 chosen files in ascending Experiment 29 row order. This matches the family IDs, number of tasks and number of files.

For each of 20 × 128 designs refit Experiment 39's distributional recipe (fit_fg8 on FG8_DKEYS and FG8_FKEYS, cross-entropy, quadratic terms, penalties 0.30 and 0.05, no cohort-specific prior, original standardization and optimizer) once. No hyperparameter search, seed replacement, retries or selection on target scores. Assert valid probabilities for every file. Retain valid nonconverged returns with provisional verdicts. Missing or invalid cells make the study incomplete. Score using the same five-threshold normalized ranked probability score (RPS) as Experiment 94. First average over human ratings within file, then files within family, then families within target cohort, then both cohorts equally. Average losses, not forecasts, over training draws and assignments. Report the eight rows for 0–7 newer blocks, both targets, draw dispersion and the average-judge baseline. Include file-weighted cross-entropy, total variation, mean ratings, mean absolute error, signed bias and Pearson, Spearman and Kendall correlations by target and number of newer blocks, averaged across fitted models. Do not treat the 128 assignments or 20 draws as independent samples of tasks.

## Two questions and decision rules

1. Does transfer still hurt? Within each target, subtract the all-same-source RPS from the all-opposite-source RPS. Predict a positive mean of the two target gaps. Require both directional means positive and the corrected lower endpoint above zero. A corrected upper endpoint below zero contradicts the prediction. Otherwise unresolved.
2. Does an approximately balanced training mix beat simple averaging? Subtract the unfitted average's loss from the mean loss across all 70 masks with three or four newer blocks, with equal target-cohort weights. Predict improvement (negative). Require a negative corrected upper endpoint and both target differences negative. A corrected lower endpoint above zero contradicts the prediction. Otherwise unresolved. This is a mean of individual models' losses, not an ensemble.

Use a paired bootstrap over target families only, conditioning on all fits. With NumPy default_rng(951231), draw indices for 50,000 resamples of eight sorted older families then 50,000 of ten sorted newer families. Use the same indices for both contrasts. Report central linear percentile 95% intervals and Bonferroni 97.5% intervals (two comparisons, nominal familywise 0.05), no p-values. No population inference over training families, solvers or raters. The tests concern a different intervention from Experiment 94. No pooling, rescue of prior decisions or paper-wide multiplicity claim.

## ICML 2027 form

**Yes** for the paper. The research uses newly collected human and model data. This specific follow-up uses existing development data, and its plan was committed after prior analyses but before these fits and tests. The optional anonymous public preregistration URL should stay blank. See [ICML guidance](https://blog.icml.cc/2026/12/28/introducing-protections-against-p-hacking-and-llm-based-p-hacking/).
