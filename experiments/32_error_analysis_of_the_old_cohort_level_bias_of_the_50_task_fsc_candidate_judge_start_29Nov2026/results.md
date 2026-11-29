# Old-cohort residuals of candidate-fsc-v1 (11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/results.md>

**TLDR:** The stable-level-bias hypothesis is **false**. Mean residual on 75 old artifacts is $+0.186$, and the 95% task-bootstrap interval is $[-0.096, +0.442]$ (includes 0). A shared shift of $-0.186$ changes RPS from 0.1031 to 0.1007 and makes cross-entropy worse.

Google Doc: <https://docs.google.com/document/d/1021Vo_gBNvf2vl6ZmQxPc7P4KChwTjAQ3HCieWeVtK8/edit>

**As of:** 11-29-2026. CPU only. $0. No new model call. Source forecasts: experiment 29 `candidate_judge_v1/per_artifact_predictions.csv`, which matches `results/nested_oof_11-27-2026.json` with maximum absolute difference 0. Bootstrap: 10,000 task resamples, seed 20261127. Harness: Python, NumPy 2.5.5, SciPy 1.18.1.

## Verdicts

| Hypothesis | Verdict |
| --- | --- |
| The old-cohort mean residual of `candidate-fsc-v1` is $+0.186$ (judge mean 2.813, human mean 2.627) | **True.** It matches the published receipt to the reported digits. |
| That bias is stable across tasks at 95% | **False.** Interval $[-0.096, +0.442]$, $p(\mathrm{bias}\le 0)=0.088$ under the task bootstrap. 56 of 75 artifacts have a positive residual, and one task has residual $-2.03$, so the mean is not a stable shift. |
| This level bias is the remaining proper-score error | **False.** Squared bias is 0.048 of the mean squared error of expected scores (MAE 0.592, MSE 0.731). The shared exponential tilt improves RPS by 0.0024 and raises CE from 1.460 to 1.494. |
| Residuals are high when the human mean is low and low when the human mean is high | **True as a description of these 75 artifacts.** Correlation of residual with human mean is $-0.596$. It is not a causal claim, and it was not a pre-registered test. |
| The new cohort's $-0.100$ bias is a stable shift either | **False.** Interval $[-0.218, +0.033]$. |
| Beating the set-aware constant makes this judge trustworthy | **False.** The proper-score bar on this opened panel is met (experiment 29). Level and shape errors remain, and the folds were already used. |

## Old cohort, 75 artifacts, 25 tasks

| Quantity | Value |
| --- | --- |
| Bias (judge mean minus human mean) | $+0.186$ $[-0.096, +0.442]$ |
| Mean residual, human mean $< 3$ (44 artifacts) | $+0.583$ |
| Mean residual, human mean $\ge 3$ (31 artifacts) | $-0.376$ |
| RPS, original / after shared shift / after per-artifact mean match / floor | 0.1031 / 0.1007 / 0.0600 / 0.0455 |
| CE, original / after shared shift / after per-artifact mean match | 1.460 / 1.494 / 0.999 |
| TVD, original / after shared shift / after per-artifact mean match | 0.427 / 0.415 / 0.292 |

The per-artifact mean match is an oracle. It uses each artifact's own human mean. It is not a judge. After that oracle, RPS is still 0.0600 against a floor of 0.0455, so matching the mean does not finish the error either.

| Human-mean bin | Artifacts | Human mean | Judge mean | Residual | Share of residual sum |
| --- | --- | ---: | ---: | ---: | ---: |
| $[0,1)$ | 11 | 0.439 | 1.188 | $+0.748$ | 0.589 |
| $[1,2)$ | 14 | 1.452 | 2.162 | $+0.710$ | 0.710 |
| $[2,3)$ | 19 | 2.412 | 2.806 | $+0.394$ | 0.535 |
| $[3,4)$ | 14 | 3.357 | 3.200 | $-0.157$ | $-0.157$ |
| $[4,5]$ | 17 | 4.647 | 4.091 | $-0.557$ | $-0.676$ |

Shares of the residual sum add to 1 and can exceed 1 in a single bin because negative bins cancel positive ones. The low bins carry the positive part of the sum. The high bins carry a negative part. That is the opposite of a constant shift.

Largest old-task mean residuals (3 artifacts each): `humaneval_47_median` $+1.08$ (human 0.33, judge 1.42); `selection_sort` $+1.08$ (1.78, 2.86); `1_MyAdd` $+0.94$ (0.50, 1.44). Most negative: `5_unsafeFormatString_safe` $-2.03$ (human 4.83, judge 2.80).

Feature correlations with the old residual are weak. The largest in magnitude are theorem ratio $-0.258$ and edit similarity $+0.242$. No single cached feature is the bias.

## New cohort, for contrast

100 artifacts, 25 tasks. Bias $-0.100$ $[-0.218, +0.033]$. Correlation of residual with human mean $-0.679$. Only 3 artifacts have human mean below 3 (mean residual $+0.885$); the other 97 have mean residual $-0.131$. Shared level correction moves RPS from 0.0424 to 0.0427. The same compression pattern shows up, and the new cohort is mostly high scores, so it does not identify a separate constant offset.

## Failure modes

- Calling $+0.186$ a confirmed level error overstates a mean whose interval includes 0.
- "Fix the bias" by shrinking every forecast toward the cohort mean does not buy a meaningful RPS gain and worsens CE.
- The oracle that matches every artifact mean still leaves RPS above the floor. Shape error remains.
- One additional numeric rating landed in experiment 09 on 11-29-2026 after the 445-rating snapshot. It is not in these forecasts.
- The association with the human mean was computed on the same opened panel that selected the head. It is a description, not a confirmed mechanism, and it must not be used to refit this candidate and then quote the same panel as confirmation.
- Task names above are the public artifact identifiers already in the experiment 29 table. No rater names are in this report.

**TLDR-end:** [ttj: old-cohort bias] The $+0.186$ stable-level-bias hypothesis is false. The mean is $+0.186$ $[-0.096, +0.442]$, and removing it barely changes RPS.
