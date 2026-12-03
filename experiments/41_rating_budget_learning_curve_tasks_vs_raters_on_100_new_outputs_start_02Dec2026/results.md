# Experiment 41 results: Rating-budget learning curve and variance decomposition on 100 new outputs (12-02-2026)

**Doc link:** `experiments/41_rating_budget_learning_curve_tasks_vs_raters_on_100_new_outputs_start_02Dec2026/results.md`

**Bottom line (`FAIL — RATER DEPTH MATERIALLY NARROWS CI (diagnostic)` under the strict `H1` `<= 0.70` gate; substantive finding: **more tasks strongly narrow intervals while extra raters per file past `r = 2` change `dRPS` width by `< 0.2%`**, diagnostic, not confirmation):** Under our pre-registered rule (`250` subsample replicates $\times$ `10,000` task-cluster bootstrap draws per grid point, `seed = 20261127`, `$0.00`, `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `no DT`, not Lean-checked proofs), `H2` (`TRUE`) and `H3` (`TRUE`) hold, **but `H1` Clause A (`width(m=25, r=2) / width(m=10, r=2) <= 0.70`) lands at `0.7131` (`0.0406 / 0.0569`, a `28.69%` reduction, missing `<= 0.7000` by `+0.0131`), triggering the pre-registered `FAIL` label (`0` post-hoc retuning)**. Crucially, `H1` missed on the small-`m=10` skewed percentile-bootstrap side (`at r=4 (all)`, `m=25 / m=10` is `0.0405 / 0.0605 = 0.6697`, a `33.03%` reduction), **not** because rater depth narrowed the interval:
1. **Direct answer — does more new data help, and which kind?** **Yes, more tasks (`m`), not more raters per file (`r > 2`).** Expanding from `m = 10` to `m = 25` new tasks shrinks mean `dRPS` `95%` CI width by `28.7%` at `r = 2` (`0.0569 -> 0.0406`) and `33.0%` at `r = 4 (all)` (`0.0605 -> 0.0405` on `candidate-fsc-v1`; `0.0673 -> 0.0445`, `33.8%` on `FG8_3fam_struct`), shrinks `dCE` width by `31.9%` (`0.515 -> 0.351`), shrinks `dTVD` width by `35.4%` (`0.1075 -> 0.0694`), and raises the share of subsets with `dRPS` `95%` upper bound `< 0` from `70.8%` (`m = 10`) to `100.0%` (`m >= 20`). By contrast, holding `m = 25` fixed and increasing ratings from `r = 1` (`100` ratings) to `r = 4 (all)` (`250` ratings, `2.5x` the human grading effort) shrinks `dRPS` CI width by only **`4.76%`** (`0.0425 -> 0.0405`, ratio `0.9524 > 0.85`), and going from `r = 2` (`200` ratings) to `r = 4 (all)` (`250` ratings) changes `dRPS` width by **`0.13%`** (`0.04056 -> 0.04050`). On the `48` files (`22` tasks) that all have `>= 3` ratings (Track B uniform depth), going from `r = 2` (`96` ratings) to `r = 3` (`144` ratings) moves `dRPS` width from `0.05674` to `0.05674` (`-0.01%`).
2. **Why (`H2 = TRUE` — exact three-level variance decomposition):** Because paired `dRPS` and `dCE` are affine linear in each file's empirical histogram $P_i$, task-mean variance $\text{Var}(\bar{d}_{t.})$ decomposes exactly into **between-task** (`4.18%` for `candidate-fsc-v1`, `14.13%` for `FG8_3fam_struct`), **true candidate-within-task `/ 4`** (`88.75%` and `79.86%`), and **finite-rater sampling noise `/ 4r`** (**`7.07%` and `6.02%`**, both `< 15%`). Thus **`92.93%` to `93.98%` of task-mean `dRPS` variance is irreducible by adding more raters to the same `100` files**: even $r \to \infty$ raters per file multiplies `m = 25` `dRPS` CI width by `0.9640` (`3.60%` narrower) for `candidate-fsc-v1` and `0.9694` (`3.06%` narrower) for `FG8_3fam_struct`. (`dCE` has a larger rater-noise share—`21.45%` and `16.93%`—so moving `r = 1 -> 2` trims `dCE` width from `0.395 -> 0.366`, and `H3 = TRUE` confirms `r = 1 -> 2` eliminates `-0.0149` single-rater `dTVD` step-discretization shift.)

- **Pre-registration:** [PREREG.md](PREREG.md) (written before tests, scripts, and execution)
- **Receipts & plot:** [results/exp41_learning_curve_12-02-2026.json](results/exp41_learning_curve_12-02-2026.json), [results/exp41_learning_curve_grid_12-02-2026.csv](results/exp41_learning_curve_grid_12-02-2026.csv), [results/exp41_variance_decomposition_12-02-2026.csv](results/exp41_variance_decomposition_12-02-2026.csv), [results/fig_exp41_learning_curve.png](results/fig_exp41_learning_curve.png)

## 1. Pre-registered hypotheses and verdicts

| Hypothesis | Rule (from [PREREG.md](PREREG.md)) | Measured value | Verdict |
| --- | --- | --- | --- |
| `H1` | On `candidate-fsc-v1` Track A: `width(m=25, r=2) / width(m=10, r=2) <= 0.70` AND `width(m=25, r=4) / width(m=25, r=1) > 0.85` | Task ratio at `r=2`: **`0.7131`** (`> 0.70` by `+0.0131`; at `r=4` it is `0.6697`); Rater ratio at `m=25`: **`0.9524 > 0.85`** | **FALSE** (missed Clause A by `+0.0131`) |
| `H2` | Finite-rater sampling share $S_{\text{rater}}$ of task-mean `dRPS` variance `< 0.15` on both judges | `candidate-fsc-v1`: **`0.0707` (`7.07%`)**; `FG8_3fam_struct`: **`0.0602` (`6.02%`)** | **TRUE** |
| `H3` | At `m=25`, `|mean dRPS(r=1) - dRPS(r=2)| <= 0.002` and `|mean dTVD(r=1) - dTVD(r=2)| >= 0.01` | `|ΔdRPS| = 0.0002 <= 0.002`; `|ΔdTVD| = 0.0149 >= 0.01` | **TRUE** |
| **Overall** | Both `H1` and `H2` hold (`PREREG.md` §4 literal label) | `H1 = FALSE` (`0.7131` vs `0.70`), `H2 = TRUE` (`7.07%` rater share) | **`FAIL — RATER DEPTH MATERIALLY NARROWS CI (diagnostic)`** *(triggered by `H1` Clause A `+0.0131` miss, not rater depth)* |

## 2. Full `100`-file new-cohort baseline (`25` tasks, `250` ratings; `RPS`, `CE`, `TVD` primary; correlations secondary)

| Forecast (`25` tasks, `100` files, `250` ratings) | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | Paired `dRPS` [95% CI] | Paired `dCE` [95% CI] | Paired `dTVD` [95% CI] | Spearman [95% CI] | Pearson [95% CI] |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `foldwise_set_aware_constant` | 0.0708 [0.0440, 0.1001] | 0.900 [0.629, 1.191] | 0.359 [0.303, 0.420] | reference | reference | reference | -0.342 [-0.599, -0.013] | -0.338 [-0.512, -0.129] |
| `candidate-fsc-v1` | 0.0424 [0.0279, 0.0581] | 0.661 [0.472, 0.862] | 0.283 [0.234, 0.336] | -0.0283 [-0.0500, -0.0095] | -0.238 [-0.430, -0.079] | -0.076 [-0.111, -0.042] | 0.383 [0.036, 0.662] | 0.827 [0.566, 0.926] |
| `FG8_3fam_struct` | 0.0329 [0.0229, 0.0430] | 0.551 [0.413, 0.691] | 0.245 [0.212, 0.282] | -0.0379 [-0.0614, -0.0169] | -0.348 [-0.554, -0.171] | -0.114 [-0.162, -0.069] | 0.655 [0.399, 0.811] | 0.930 [0.821, 0.966] |

## 3. Rating-budget learning curve across tasks $m$ and max ratings per file $r$ (Track A, `100` files)

| Judge | Tasks `m` | Max Raters `r` | Mean Total Ratings | `dRPS` Mean | `dRPS` `95%` Width (Point SD) | Share `dRPS` Upper `< 0` | `dCE` `95%` Width | `dTVD` Mean (`95%` Width) |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: | --- |
| `candidate-fsc-v1` | 10 | 1 | 40.0 | -0.0297 | 0.0624 (0.0143) | 0.672 | 0.544 | -0.0621 (0.0998) |
| `candidate-fsc-v1` | 10 | 2 | 80.0 | -0.0269 | 0.0569 (0.0127) | 0.700 | 0.489 | -0.0766 (0.1080) |
| `candidate-fsc-v1` | 10 | 3 | 99.2 | -0.0281 | 0.0576 (0.0131) | 0.732 | 0.493 | -0.0736 (0.1052) |
| `candidate-fsc-v1` | 10 | 4 (all) | 99.7 | -0.0298 | 0.0605 (0.0130) | 0.708 | 0.515 | -0.0769 (0.1075) |
| `candidate-fsc-v1` | 15 | 1 | 60.0 | -0.0277 | 0.0510 (0.0089) | 0.868 | 0.469 | -0.0645 (0.0853) |
| `candidate-fsc-v1` | 15 | 2 | 120.0 | -0.0287 | 0.0503 (0.0088) | 0.952 | 0.433 | -0.0803 (0.0906) |
| `candidate-fsc-v1` | 15 | 4 (all) | 150.0 | -0.0285 | 0.0505 (0.0083) | 0.960 | 0.438 | -0.0758 (0.0901) |
| `candidate-fsc-v1` | 20 | 1 | 80.0 | -0.0283 | 0.0465 (0.0057) | 0.976 | 0.411 | -0.0648 (0.0751) |
| `candidate-fsc-v1` | 20 | 2 | 160.0 | -0.0289 | 0.0455 (0.0051) | 1.000 | 0.407 | -0.0805 (0.0804) |
| `candidate-fsc-v1` | 20 | 4 (all) | 200.0 | -0.0286 | 0.0446 (0.0055) | 1.000 | 0.386 | -0.0762 (0.0783) |
| `candidate-fsc-v1` | 25 | 1 | 100.0 | -0.0286 | 0.0425 (0.0031) | 1.000 | 0.395 | -0.0656 (0.0687) |
| `candidate-fsc-v1` | 25 | 2 | 200.0 | -0.0284 | 0.0406 (0.0009) | 1.000 | 0.366 | -0.0805 (0.0712) |
| `candidate-fsc-v1` | 25 | 3 | 248.0 | -0.0283 | 0.0401 (0.0000) | 1.000 | 0.350 | -0.0756 (0.0700) |
| `candidate-fsc-v1` | 25 | 4 (all) | 250.0 | -0.0283 | 0.0405 (0.0000) | 1.000 | 0.351 | -0.0756 (0.0694) |
| `FG8_3fam_struct` | 10 | 1 | 40.0 | -0.0393 | 0.0691 (0.0153) | 0.916 | 0.596 | -0.0857 (0.1039) |
| `FG8_3fam_struct` | 10 | 2 | 80.0 | -0.0366 | 0.0644 (0.0138) | 0.976 | 0.554 | -0.1107 (0.1345) |
| `FG8_3fam_struct` | 10 | 4 (all) | 99.7 | -0.0397 | 0.0673 (0.0140) | 0.988 | 0.576 | -0.1162 (0.1434) |
| `FG8_3fam_struct` | 15 | 4 (all) | 150.0 | -0.0378 | 0.0557 (0.0097) | 1.000 | 0.478 | -0.1127 (0.1172) |
| `FG8_3fam_struct` | 20 | 4 (all) | 200.0 | -0.0380 | 0.0491 (0.0062) | 1.000 | 0.420 | -0.1136 (0.1025) |
| `FG8_3fam_struct` | 25 | 1 | 100.0 | -0.0380 | 0.0464 (0.0031) | 1.000 | 0.421 | -0.0888 (0.0713) |
| `FG8_3fam_struct` | 25 | 2 | 200.0 | -0.0379 | 0.0445 (0.0010) | 1.000 | 0.394 | -0.1142 (0.0902) |
| `FG8_3fam_struct` | 25 | 3 | 248.0 | -0.0379 | 0.0439 (0.0000) | 1.000 | 0.382 | -0.1136 (0.0920) |
| `FG8_3fam_struct` | 25 | 4 (all) | 250.0 | -0.0379 | 0.0445 (0.0000) | 1.000 | 0.383 | -0.1136 (0.0938) |

All `32` `(model, m, r)` grid rows are recorded in [results/exp41_learning_curve_grid_12-02-2026.csv](results/exp41_learning_curve_grid_12-02-2026.csv). On **Track B** (exact uniform depth $r \in \{1, 2, 3\}$ on the `48` files across `22` tasks with $\ge 3$ ratings), `candidate-fsc-v1` mean `dRPS` `95%` width goes `0.0599` ($r=1$) -> `0.0567` ($r=2$) -> `0.0567` ($r=3$), and `FG8_3fam_struct` goes `0.0648` ($r=1$) -> `0.0619` ($r=2$) -> `0.0620` ($r=3$).

## 4. Hierarchical variance decomposition (`25` new tasks $\times 4$ candidates/task = `100` files, `250` ratings)

| Judge | Metric | Grand Mean | Observed Task-Mean Var $\text{Var}(\bar{d}_{t.})$ | Between-Task Share (`irreducible by r`) | True Candidate/4 Share (`irreducible by r`) | Finite-Rater Share (`shrinks as 1/r`) | Width Multiplier at $r \to \infty$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `candidate-fsc-v1` | `dRPS` | -0.0283 | 0.002810 | **4.18%** (`0.000118`) | **88.75%** (`0.009974 / 4`) | **7.07%** (`0.000794 / 4`) | **0.9640x** |
| `candidate-fsc-v1` | `dCE` | -0.2383 | 0.214485 | **17.60%** (`0.037748`) | **60.95%** (`0.522903 / 4`) | **21.45%** (`0.184043 / 4`) | **0.8863x** |
| `candidate-fsc-v1` | `dTVD` (2-level) | -0.0756 | 0.008501 | **55.66%** (`0.004731`) | **44.34%** (`0.015077 / 4`, incl. rater) | n/a (nonlinear) | n/a |
| `FG8_3fam_struct` | `dRPS` | -0.0379 | 0.003400 | **14.13%** (`0.000480`) | **79.86%** (`0.010860 / 4`) | **6.02%** (`0.000818 / 4`) | **0.9694x** |
| `FG8_3fam_struct` | `dCE` | -0.3485 | 0.251535 | **26.33%** (`0.066241`) | **56.73%** (`0.570806 / 4`) | **16.93%** (`0.170369 / 4`) | **0.9114x** |
| `FG8_3fam_struct` | `dTVD` (2-level) | -0.1136 | 0.014899 | **73.89%** (`0.011009`) | **26.11%** (`0.015562 / 4`, incl. rater) | n/a (nonlinear) | n/a |

Re-running on the `11-30` `254`-rating sync (`51` files at `2`, `44` at `3`, `5` at `4`) leaves `P` and every variance component identical to `8` decimals (`max |P_254 - P_250| = 0.0`).

## 5. Denominators, completeness, and caveats

- **Denominators & completeness:** `100/100` new artifacts across `25/25` tasks (`250/250` ratings in `DEV_HISTORY_445`: `0` files with `1` rating, `52` with `2`, `46` with `3`, `2` with `4`; `254/254` in `11-30`: `51` with `2`, `44` with `3`, `5` with `4`). Standalone uniform `r = 4` spans only `2` files across `2` tasks in `DEV_HISTORY_445` (below the `< 5`-task standalone bootstrap gate), so its exact descriptive values (`candidate-fsc-v1` `dRPS = -0.0120`, `dCE = -0.1481`, `dTVD = -0.1171`; `FG8_3fam_struct` `dRPS = -0.0083`, `dCE = -0.1048`, `dTVD = -0.0826`) are logged in `track_b.ge4_files_descriptive` and retained in all Track A `r = 4` configurations (`0` failed or silently dropped entries).
- **Caveats:**
  1. **Diagnostic, not confirmation:** All `100` new outputs belong to `DEV_HISTORY_445` (`74.0%` fives); `no DT`; not Lean-checked proofs.
  2. **Why `candidate-within-task / 4` (`88.8%`) is large here:** On the new cohort, `4` distinct vendor agents attempt each task, so `d_{ti}` varies strongly across agents on hard tasks (`heap_sort`, `topological_sorting`). That variance shrinks if we evaluate more tasks $m$ ($\propto 1/m$) or more independent solver families $K$ per task ($\propto 1/K$), **never** by adding more human raters $r$ to the same files.

## Appendix: Provenance and Source File for Every Number

- **Execution harness & model:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`), orchestrated by `Gemini 4 Carbon (High)` in `Antigravity CLI`, `$0.00` spend, `0` model calls, `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, and `XAI_API_KEY` unset.

| Number(s) in Report | Exact Source File & Field / Row |
| --- | --- |
| Hypothesis ratios `0.7131`, `0.9524`, `0.0707`, `0.0602`, `0.0002`, `0.0149` & verdict | `results/exp41_learning_curve_12-02-2026.json` `hypotheses` |
| Baseline `100`-file `RPS`, `CE`, `TVD`, `dRPS`, `dCE`, `dTVD`, `Spearman`, `Pearson` (Section 2) | `results/exp41_learning_curve_12-02-2026.json` `baseline_new100_panel` |
| Track A `32`-point `(m, r)` grid (`dRPS`, `dCE`, `dTVD` means, widths, SDs, `< 0` shares; Section 3) | `results/exp41_learning_curve_grid_12-02-2026.csv` rows `2–33` |
| Track B `48`-file `>= 3`-rater uniform widths & `2`-file `r=4` descriptive values | `results/exp41_learning_curve_12-02-2026.json` `track_b_uniform_ge3_and_r4` |
| Three-level & two-level variance decompositions (`250` & `254` ratings; Section 4) | `results/exp41_variance_decomposition_12-02-2026.csv` rows `2–7` & `results/exp41_learning_curve_12-02-2026.json` `variance_decomposition_250` / `_254_sensitivity` |

## Light QA note (12-03-2026)

Light QA (12-03-2026, ub9sc, Claude Sonnet 5.5 in a headless Claude Code run, CPU reads only, no model call on the data, analysis code not re-run): re-read this whole results.md (not only the job log) and checked that the bottom line, the hypothesis table and the body tables agree; re-did the arithmetic that can be redone from the printed numbers (differences of rounded RPS values, ratios, percentage shares); confirmed every linked file in this folder exists; scanned the folder for API keys, private keys and e-mail addresses (none found). Not done: re-deriving numbers from the CSV/JSON receipts, re-running scripts or tests, independent re-review by another model (the full mega QA is a separate task).

**This experiment:** Read the verdict as the literal pre-registered label, not the substance: H1 Clause A misses its 0.70 bar by +0.0131 (0.7131), which triggers 'FAIL — RATER DEPTH MATERIALLY NARROWS CI', while the data show the opposite (more tasks narrow intervals, extra raters past r = 2 barely do; rater ratio 0.9524). Arithmetic checked: 1 - 0.7131 = 28.69%; 1 - 0.6697 = 33.03%; the variance shares sum to 100% for each judge and metric (4.18 + 88.75 + 7.07; 14.13 + 79.86 + 6.02; 17.60 + 60.95 + 21.45). The 0.13% width change from r = 2 to r = 4 uses unrounded widths (0.04056 vs 0.04050 prints about 0.15%).
