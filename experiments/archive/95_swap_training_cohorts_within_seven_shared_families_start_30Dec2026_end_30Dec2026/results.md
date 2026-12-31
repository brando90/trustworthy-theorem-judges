# Changing the training cohort within seven shared task families (12-30-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/95_swap_training_cohorts_within_seven_shared_families_start_30Dec2026_end_30Dec2026/results.md>

**Status:** DONE (started 12-30-2026 23:15 CST)

**Last updated:** 12-30-2026 23:38 CST

| Phase | Status | Evidence |
|---|---|---|
| Design following Experiment 94 | DONE | [Plan committed before swaps](https://github.com/brando90/trustworthy-theorem-judges/commit/4865820f) |
| Source assignments | DONE | [All 2,560 converged fits](swaps.npz) and [metrics](summary.json) |
| Verification and paper | DONE | Isolated replay passed. [Checkpoint](CKPT_swaps.md) |

The same distributional judge predicted coverage ratings less accurately when trained on the opposite cohort, even with identical training family names. The mean penalty was **+0.03263** ranked probability score (RPS), with a corrected interval of **[+0.01538, +0.05224]**. Mixing training cohorts did not reliably beat the simple average of three judges. These are previously examined files. The proposed human study stays sealed.

| Preregistered difference in RPS | Older target | Newer target | Equal cohorts | 95% interval | Bonferroni 97.5% interval | Verdict |
|---|---:|---:|---:|---|---|---|
| Opposite minus same training cohort | +0.03041 | +0.03484 | +0.03263 | [0.01728, 0.04959] | [0.01538, 0.05224] | Supported on this panel |
| Balanced training minus averaging | −0.01752 | +0.00733 | −0.00509 | [−0.01666, 0.00607] | [−0.01822, 0.00753] | Unresolved |

Lower is better. We resampled eight older and ten newer target families separately 50,000 times (seed 951231). These paired intervals condition on the seven training families and the fitted models. No p-values. The second contrast averages losses over the 70 assignments with three or four newer blocks. It does not combine their predictions.

### All assignments

In each of 20 draws we sampled an older and a newer task within each shared family, then three files per task. Each model used one block per family, so every training set had 21 files. The 128 assignments reuse the same sampled blocks. Each cell below is the mean family-weighted RPS over assignments of the given size, with the standard deviation of that mean across 20 draws. Draws reuse files.

| Newer blocks out of 7 | Assignments | Older target, mean ± SD | Newer target, mean ± SD |
|---:|---:|---:|---:|
| 0 | 1 | 0.09523 ± 0.00494 | 0.06767 ± 0.02885 |
| 1 | 7 | 0.10141 ± 0.00493 | 0.05382 ± 0.00650 |
| 2 | 21 | 0.10591 ± 0.00390 | 0.04633 ± 0.00326 |
| 3 | 35 | 0.10966 ± 0.00285 | 0.04250 ± 0.00250 |
| 4 | 35 | 0.11321 ± 0.00239 | 0.04034 ± 0.00217 |
| 5 | 21 | 0.11717 ± 0.00262 | 0.03913 ± 0.00205 |
| 6 | 7 | 0.12317 ± 0.00424 | 0.03745 ± 0.00282 |
| 7 | 1 | 0.12564 ± 0.00586 | 0.03283 ± 0.00085 |
| Unfitted average | — | 0.12895 | 0.03409 |

The older target contains 27 files on nine tasks in eight families, with 75 ratings. The newer target contains 40 files on ten tasks in ten families, with 100 ratings. The two cohorts contribute equally after averaging over families within cohort. This 175-rating target comes from the 445-rating snapshot, not the later 449-rating snapshot. The baseline uses cached Argon, Opus and Astra probabilities. The fit uses the fixed distributional recipe from Experiment 39. The data include Argon's failed prompt control and two Opus clients. No new generation, outreach, GPU jobs or paid calls. The [metrics file](summary.json) also gives file-weighted RPS, natural-log loss, total variation, average ratings, bias, mean absolute error and Pearson, Spearman and Kendall correlations.

Training on older examples alone gave the distributional judge 0.09523 on the older target and 0.06767 on the newer one. With newer examples alone the corresponding scores were 0.12564 and 0.03283. In particular, transfer worsens this judge relative to its own same-cohort score in both directions, yet on the older target its transfer point estimate is still slightly below the average's 0.12895. A transfer penalty does not imply that averaging always wins.

**Scope.** This follow-up selected the convergent recipe after seeing Experiment 94. It neither revises that analysis nor provides independent replication. Matching family names and file counts still permits changes in tasks, solver behavior, rating density and raters. This is a sensitivity analysis for the proposed study, not authority to change production weights.

### Reproduction · 12-30-2026

[Original plan](https://github.com/brando90/trustworthy-theorem-judges/blob/4865820f/experiments/95_swap_training_cohorts_within_seven_shared_families_start_30Dec2026/PREREG.md) · [Light QA](../../../paper_latex/ICML_2027_Trustworthy_Judges/qa/qa_wave4_12-30-2026.md) · [Dated notes](https://docs.google.com/document/d/1GM-v0R-TIqbNKJSktfu-jUbgvT3zsvM3bVm3YezdcwY) · [Technical report](../../../paper_latex/mega_tech_report/mega_tech_report.pdf) · [Numerical package](../../../paper_latex/ICML_2027_Trustworthy_Judges/training_cohorts.zip)

Extract the package into an empty directory. Run `python -I -B verify.py` there with Python 3.11.6, NumPy 2.2.6 and SciPy 1.16.3. The isolated run reproduced all 4,710 fits and six comparisons. In a full checkout, run `python experiments/archive/95_swap_training_cohorts_within_seven_shared_families_start_30Dec2026_end_30Dec2026/verify_numbers.py` from the repository root with PyMuPDF also installed. It independently checks the score, intervals and printed values. No API calls, cluster jobs or new human ratings. Cost $0.00.

**TLDR-end:** [trustworthy-theorem-judges: Wave 4] Across 18 target families the training cohort mattered. Mixing cohorts did not establish a gain over averaging.
