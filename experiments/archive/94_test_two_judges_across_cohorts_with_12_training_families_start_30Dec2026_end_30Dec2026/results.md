# Training cohort and specification judge accuracy (12-30-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/94_test_two_judges_across_cohorts_with_12_training_families_start_30Dec2026_end_30Dec2026/results.md>

**Status:** DONE (started 12-30-2026 23:09 CST)
**Last updated:** 12-30-2026 23:38 CST

| Phase | Status | Evidence |
|---|---|---|
| Design | DONE | [Plan committed before fits](https://github.com/brando90/trustworthy-theorem-judges/commit/7cbfa4fe) |
| Matched fits and full-source checks | DONE | [2,150 optimizer outcomes](fits.csv) and [7,525 prediction rows](predictions.csv) |
| Paper and verification | DONE | Isolated replay passed. See [checkpoint](CKPT_wave4.md) |

The distributional judge had a lower family-weighted ranked probability score (RPS) than averaging when fitted within the cohort (0.07009 versus 0.07955) but a higher one after transfer (0.11259). The same-cohort advantage reverses with file weighting (0.08351 versus 0.07797). Neither proposed recipe cleared the historical screen. All decisions are **provisional** under the registered convergence rule. The prospective human study remains sealed.

### Four comparisons on previously opened data

Each fit saw three files from each of 12 tasks in 12 families. Each target family was excluded completely. We used 20 draws per training source and kept every returned forecast. The 445 ratings of 175 files cover 50 tasks in 25 families. These ratings precede the additional four ratings on the paper's 449-rating panel. Lower scores are better. Positive differences mean the transferred fit lost.

| Other-cohort fit minus comparator | Family mean | 95% interval | Bonferroni 98.75% interval | Positive families | Older / newer target | Equal files |
|---|---:|---|---|---:|---:|---:|
| Ordinal minus average | +0.15871 | [0.13914, 0.17891] | [0.13421, 0.18454] | 25/25 | +0.18056 / +0.15076 | +0.17455 |
| Ordinal minus same cohort | +0.15239 | [0.11666, 0.18700] | [0.10627, 0.19670] | 24/25 | +0.19779 / +0.12094 | +0.15907 |
| Distributional minus average | +0.03304 | [0.02241, 0.04485] | [0.01982, 0.04865] | 22/25 | +0.00407 / +0.05728 | +0.04847 |
| Distributional minus same cohort | +0.04250 | [0.02887, 0.05576] | [0.02510, 0.05944] | 22/25 | +0.02023 / +0.05679 | +0.04293 |

The intervals resample whole target families 50,000 times with seed 94030, conditioning on the overlapping fits and observed ratings. They do not cover new raters or refitting. No p-values. The two target columns average within each cohort's available families, seven of which occur in both cohorts.

### Convergence, exposure and planning

The distributional optimizer converged in 1,000/1,000 matched and 75/75 full fits. The ordinal optimizer converged in 498/500 matched older-source fits and 72/500 newer-source fits, plus 52/75 full fits. The other 453 returned valid forecasts. No retry or exclusion. The 36 files per matched fit had 93–102 ratings on older and 82–96 on newer training draws. Argon's failed prompt control and the mixed Opus clients persist. The comparison does not isolate causes of cohort shift.

With all eligible files and both cohorts pooled, family-weighted scores were 0.06674 ordinal and 0.07267 distributional. Using all opposite-cohort files gave 0.20248 and 0.09216. This comparison changes training size as well as composition. [Complete diagnostics](summary.json) give each target, comparator, dispersion over training draws, natural-log loss, total variation, mean estimates, bias, absolute error and correlations.

For fixed predictions, replacing a common fraction of every file's rating distribution by that file's most favorable alternative can erase the gap at 39.12% for ordinal and 27.94% for distributional. We average the paired loss differences across fits before choosing a label per file. This is an adversarial bound, not an estimate of rater behavior.

At 51 independent families, the planning approximation gives detectable gaps of 0.02039 and 0.01157 at 80% power and two-sided 5%, or 0.02430 and 0.01379 with four comparisons. Both adjusted figures exceed 0.01 and fall below 0.0351. The original 51-family proposal targeted a constant. These are sensitivity calculations using historical family variation, not measured power for fresh ratings or evidence of sign-off.

### Reproduction · 12-30-2026

[Original plan](https://github.com/brando90/trustworthy-theorem-judges/blob/7cbfa4fe/experiments/94_test_two_judges_across_cohorts_with_12_training_families_start_30Dec2026/PREREG.md) · [Light QA](../../../paper_latex/ICML_2027_Trustworthy_Judges/qa/qa_wave4_12-30-2026.md) · [Dated notes](https://docs.google.com/document/d/1GM-v0R-TIqbNKJSktfu-jUbgvT3zsvM3bVm3YezdcwY) · [Technical report](../../../paper_latex/mega_tech_report/mega_tech_report.pdf) · [Numerical package](../../../paper_latex/ICML_2027_Trustworthy_Judges/training_cohorts.zip)

Extract the package into an empty directory. Run `python -I -B verify.py` there with Python 3.11.6, NumPy 2.2.6 and SciPy 1.16.3. The isolated run reproduced all 4,710 fits and six comparisons. In a full checkout, run `python experiments/archive/95_swap_training_cohorts_within_seven_shared_families_start_30Dec2026_end_30Dec2026/verify_numbers.py` from the repository root with PyMuPDF also installed. It independently checks the score, intervals and printed values. No API calls, cluster jobs or new human ratings. Cost $0.00.

**TLDR-end:** [trustworthy-theorem-judges: Wave 4] Neither recipe passed the transfer screen. Only one converged throughout. Fresh human validation remains open.
