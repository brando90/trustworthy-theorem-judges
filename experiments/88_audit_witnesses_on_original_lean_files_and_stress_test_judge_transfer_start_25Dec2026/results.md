# Original Lean obligations and refitted judge transfer (12-25-2026)

**Doc link:** [Dated Google Doc](https://docs.google.com/document/d/18U1hNokkwgCBwLJvwHhYU-PKSnF6u5qcQb7KubMvTTw/edit) · [GitHub](https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/88_audit_witnesses_on_original_lean_files_and_stress_test_judge_transfer_start_25Dec2026_end_25Dec2026/results.md)

**Status:** Refitting and paired comparisons verified. Lean audit and independent review pending.

## Refit the judge after deleting a task

The older cohort contains 195 ratings on 75 files and the newer contains 254 ratings on 100 files. Each has 25 task identifiers. We use the public, previously examined forecasts of Argon, Opus and Astra with gold and complete Lean files, including proof bodies, from Experiment 87. We held out one task from each side, preserving all files on a task as a unit. Only the remaining source tasks were available for fitting and penalty selection. Lower normalized ranked probability score (RPS) is better.

| Source → target | Difference in RPS | Original | Range over 625 paired omissions | Reversals |
| --- | --- | ---: | ---: | ---: |
| Older → newer | Six features minus average | +0.3651 | +0.2898 to +0.4456 | 0 |
| Newer → older | Six features minus average | +0.0377 | +0.0242 to +0.0520 | 0 |
| Older → newer | Fitted mixture minus average | +0.0164 | +0.0112 to +0.0221 | 0 |
| Newer → older | Fitted mixture minus average | +0.0095 | +0.0065 to +0.0131 | 0 |
| Older → newer | RPS fit minus fitted Pearson | −0.0060 | −0.0394 to +0.0693 | 103 |
| Newer → older | RPS fit minus fitted Pearson | +0.0082 | −0.0149 to +0.0186 | 56 |

Dropping just one training task reversed the ordering of the two objectives in 4/25 and 2/25 cases. The change of cohort is much larger than any one deletion. A simple average beats the six-feature RPS fit and the fitted mixture under every deletion examined. Other losses were outside this sensitivity test. The full estimates and validation scores matched Experiment 87, all 5,408 optimizer calls succeeded, and the two-worker and three-worker runs agreed byte for byte. The [deletion ranges](refit.json) describe overlapping perturbations of fixed data, without independent replications or new confidence intervals.

## Requiring evidence to flag a defect

On the older 24-task bank, we paired all 216 model–item records across Experiments 79 and 80. Each model saw 24 rewrites intended to preserve meaning and 48 defects. Both systems saw Python, candidate and gold statements with proof bodies masked. The witness request also supplied argument types and different instructions. A missing proof counts as no certified flag. It leaves the case unresolved.

| Model | Text false flags / 24 | Raw witness false flags / 24 | Verified false flags / 24 | Text defect flags / 48 | Raw witness flags / 48 | Verified flags / 48 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Opus 5.5 | 0 | 0 | 0 | 48 | 47 | 46 |
| Gemini 4 Neon | 0 | 0 | 0 | 48 | 47 | 47 |
| GPT-6 Astra | 2 | 0 | 0 | 48 | 47 | 47 |

Astra's two false flags were absent before the verifier ran. Switching prompts lost one true flag per model, all on the same previously documented ambiguous rendering. Verification lost one additional Opus flag. Neither change increased the number of true flags. All 72 unsoundness cases across the three models received proofs. The four missing proofs were for incomplete specifications. These are repeated model decisions on shared tasks.

The fallback that forces validity probability to zero only when there is a proof changed **zero thresholded text decisions**. Its binary mean squared error difference versus text was −0.000851 for Opus [−0.001294, −0.000489], −0.0000042 for Neon [−0.0000181, 0] and −0.0000042 for Astra [−0.0000084, −0.000000014]. These small changes follow from hardening already correct probabilities on the verified subset. The [full paired tables](paired_decisions.json) include all discordances and conditional percentile intervals from 10,000 resamples of 24 whole tasks. The intervals hold the saved model calls fixed. These are descriptive, post hoc checks.
