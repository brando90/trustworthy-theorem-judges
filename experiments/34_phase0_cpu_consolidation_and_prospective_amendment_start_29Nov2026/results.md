# Experiment 34 results: Phase 0 CPU consolidation and prospective amendment (11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results.md>

**TLDR:** Phase 0 is complete locally (`$0`, CPU only, no push, no email). The dated Experiment 02 T/A/H amendment locks the `445`-rating snapshot as `DEV_HISTORY_445`. The Wave-2 power script still finds Experiment 30's extrapolation crossing at `m = 23` and Experiment 15's middle 80% power counts `13 / 49 / 234` and `37 [3-155]`; 80% power for the `0.0351` constant-bar effect under the Experiment 30 interval SD is `51` families, so `23` is a floor, not an 80% power size. On the opened 50-task panel, `h4_struct` (no H2) clears the fold-wise set-aware constant but is **strictly worse** than `candidate-fsc-v1`. `FG8_3fam_struct + thm_ratio` clears the constant and **beats** `FG8_3fam_struct`, but its RPS gain versus `candidate-fsc-v1` is `-0.0056 [-0.0151, +0.0030]` and does **not** clear a strict 95% interval. Experiment 23's VB256 rerun is stalled; Experiments 31 and 32 validate at `009a492`, `d2dc60c`, and `0235691`. New files contain no rater names, raw private ratings, or credentials.

**As of:** 11-29-2026, America/Los_Angeles. CPU only. `$0`. No new model, API, Lean, or prover call. Head: `418443b`. Harness: Python 3.13, NumPy 2.5.5, SciPy 1.18.1. Nested-CV runtime 57.9 seconds. Unit tests: 14 passed.

## 1. Prospective T/A/H split and data-use amendment

The dated amendment is [PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md](../02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md). It does not overwrite `PRIORITY_2_VS_4_11-09-2026.md`, `config.json`, or other historical Experiment 02 files.

It freezes:

- `DEV_HISTORY_445`: the `50` task families, `175` artifacts, and `445` ratings already opened in Experiments 27–32, including the Experiment 27 split and the Experiment 28/29 `cv5_fold` draw. Permitted uses are audit, diagnosis, and planning. Forbidden uses are fitting or selecting a judge on this panel and reporting that score as a sealed Wave-2 confirmation, or turning Experiment 32 residuals into features that are then "confirmed" on the same ratings.
- Disjoint Wave-2 *rules* for training, validation, and sealed-test pools along grouped task families (`T`), new solver-configuration identities (`A`), and new rater IDs (`H`). The exposed rater roster is listed by ID only (`A1`, `T01`–`T30`, `V01`, `V02`, `V04`, and May-2026 `T10`, `T19`, `T23`).
- Exact new Wave-2 IDs are **not** invented here. A follow-on dated roster, written before any Wave-2 packet is sent, must list them and assert disjointness from `DEV_HISTORY_445`.

## 2. Wave-2 power and sample-size curve

Receipts: [results/wave2_power_11-29-2026.md](results/wave2_power_11-29-2026.md), [results/wave2_power_11-29-2026.json](results/wave2_power_11-29-2026.json). The script is deterministic and unit-tested. Experiment 15 numbers were recomputed live from the archived sources via `costed_allocation.compute()`.

| Published check | Reproduced? |
| --- | --- |
| Experiment 30 extrapolation `upper(m) = -0.035133 + 0.037142 * sqrt(20/m)` crosses 0 at `m = 23` (`+0.0003` at 22, `-0.0005` at 23) | **Yes** |
| Experiment 15 middle-case 80% power `13 / 49 / 234` for gaps `0.0242 / 0.0123 / 0.0056` | **Yes** |
| Experiment 15 `+/-0.01` half-width `37 [3-155]` (middle [low-high]) | **Yes** |

These are different questions. The `m = 23` figure holds the 20-task point estimate fixed and shrinks only the upper distance as `1/sqrt(m)`. It is not 80% power. 80% power at a two-sided 5% level to detect the same `0.0351` effect, using the task-level SD implied by that interval (`0.0894`), is **`51`** families, because the measured 20-task interval still includes 0. If the scientifically relevant contrast is a small increment over `candidate-fsc-v1`, the Experiment 15 middle/high rows (`49`–`234` or more) apply. Experiment 33 already says not to power Wave-2 solely around the `-0.005` CE-versus-Pearson residual.

The live high-variability 80% power count at the `0.0056` gap is `1000` in this recompute versus `999` in the Experiment 15 prose table, a one-count difference from full-precision implied SDs. The middle row, which the docs quote, is unchanged at `234`.

## 3. Capped H3-free 5-fold nested-CV check

Receipts: [results/nested_cv_445_11-29-2026.md](results/nested_cv_445_11-29-2026.md), [results/nested_cv_445_11-29-2026.json](results/nested_cv_445_11-29-2026.json), [results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv](results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv). The forecast CSV has only `item`, `task`, `set`, `cv5_fold`, `model`, and six probabilities.

Protocol, followed strictly:

- Frozen `445` ratings, `175` artifacts, `50` tasks. Outer folds are the Experiment 28/29 `cv5_fold` IDs (`10` tasks held out each time).
- H3 excluded. No Experiment 32 residual feature, offset, or tilt entered any model.
- `h4_struct`: cumulative logit on the three H4 expected scores plus `thm_ratio`, `excess_thm_log`, `ident_jaccard`, `edit_similarity`. All six legacy H2 calls (three H2 Astra repeats and three H2 Opus repeats) are dropped. Inner-fold grid matches Experiment 29 (`alpha` in `{0,1}`, mix in `{0,0.25}`, temperature in `{1,1.5}`, objective in `{ce,rps}`), seed `20261127+fold`.
- `FG8_3fam_struct + thm_ratio`: Experiment 28 MK calibrator, FG8 distributions/features plus `thm_ratio`. Inner-fold grid and `make_4fold_inner_tasks` match Experiment 28.
- Comparators: fold-wise set-aware constant; published `candidate-fsc-v1` out-of-fold forecasts; `FG8_3fam_struct` re-fit on the same protocol (Experiment 28 had selected FG8 in all five frontier-global folds).
- Metrics: RPS, cross-entropy (CE), and total variation distance (TVD) first, with 10,000-draw paired task-cluster bootstrap 95% CIs, seed 20261127. Old/new breakdown and signed bias (`judge − human`) are reported. Spearman and Pearson are secondary.
- A model **clears the constant bar** only under the Experiment 29 `works` rule (RPS 95% CI entirely `< 0` and point CE and TVD not worse). A model **beats** a baseline only if the paired RPS 95% CI versus that baseline lies entirely below 0. A better point estimate whose interval includes 0 is **FALSE**.

### Alignment with published baselines

| Check | Result |
| --- | --- |
| `candidate-fsc-v1` pooled RPS | `0.068432` vs published `0.0684` (abs diff `3.2e-5`) |
| Fold-wise set-aware constant pooled RPS | `0.118638` vs published `0.1186` (abs diff `3.8e-5`) |
| `FG8_3fam_struct` pooled RPS / CE / TVD | `0.068497` / `0.914` / `0.340` vs published `nested_frontier_global` `0.0685` / `0.914` / `0.340` (RPS abs diff `3e-6`) |
| FG8 inner-fold hyperparameters | All five folds chose CE, `alpha=0.3`, `eta=0`, `use_quad=True`, matching Experiment 28 |

### Primary metrics

Point estimates are means over artifacts. Intervals are 10,000-draw task bootstraps, seed 20261127. Lower is better for RPS, CE and TVD. Bias is judge mean minus human mean on the `0–5` scale. Spearman and Pearson are secondary.

| Forecast | Cohort | RPS [95%] | CE [95%] | TVD [95%] | Bias (judge vs human) | Spearman | Pearson |
| --- | --- | --- | --- | --- | --- | ---: | ---: |
| Fold-wise set-aware constant | pooled | 0.1186 [0.0924, 0.1458] | 1.308 [1.089, 1.527] | 0.492 [0.435, 0.550] | -0.025 (3.716 vs 3.742) | 0.430 | 0.625 |
| Fold-wise set-aware constant | old | 0.1825 [0.1513, 0.2169] | 1.853 [1.725, 1.996] | 0.670 [0.627, 0.714] | -0.072 (2.555 vs 2.627) | — | — |
| Fold-wise set-aware constant | new | 0.0708 [0.0440, 0.1001] | 0.900 [0.629, 1.191] | 0.359 [0.303, 0.420] | +0.009 (4.588 vs 4.578) | — | — |
| candidate-fsc-v1 (Exp 29) | pooled | 0.0684 [0.0528, 0.0866] | 1.003 [0.804, 1.232] | 0.345 [0.303, 0.388] | +0.023 (3.764 vs 3.742) | 0.775 | 0.898 |
| candidate-fsc-v1 | old | 0.1031 [0.0797, 0.1340] | 1.460 [1.168, 1.840] | 0.427 [0.373, 0.483] | +0.186 (2.813 vs 2.627) | — | — |
| candidate-fsc-v1 | new | 0.0424 [0.0279, 0.0581] | 0.661 [0.472, 0.862] | 0.283 [0.234, 0.336] | -0.100 (4.478 vs 4.578) | — | — |
| FG8_3fam_struct (Exp 28 protocol) | pooled | 0.0685 [0.0526, 0.0865] | 0.914 [0.753, 1.081] | 0.340 [0.297, 0.387] | -0.001 (3.741 vs 3.742) | 0.852 | 0.890 |
| FG8_3fam_struct | old | 0.1159 [0.0917, 0.1428] | 1.398 [1.214, 1.595] | 0.467 [0.407, 0.529] | +0.172 (2.799 vs 2.627) | — | — |
| FG8_3fam_struct | new | 0.0329 [0.0229, 0.0430] | 0.551 [0.413, 0.691] | 0.245 [0.212, 0.282] | -0.131 (4.447 vs 4.578) | — | — |
| h4_struct (H2-free) | pooled | 0.0744 [0.0572, 0.0936] | 1.077 [0.862, 1.306] | 0.361 [0.313, 0.411] | +0.005 (3.747 vs 3.742) | 0.800 | 0.888 |
| h4_struct | old | 0.1153 [0.0894, 0.1469] | 1.587 [1.297, 1.926] | 0.466 [0.407, 0.524] | -0.011 (2.615 vs 2.627) | — | — |
| h4_struct | new | 0.0436 [0.0282, 0.0598] | 0.694 [0.483, 0.914] | 0.283 [0.227, 0.341] | +0.017 (4.596 vs 4.578) | — | — |
| FG8_3fam_struct + thm_ratio | pooled | 0.0628 [0.0489, 0.0782] | 0.876 [0.725, 1.029] | 0.328 [0.287, 0.371] | -0.010 (3.732 vs 3.742) | 0.866 | 0.916 |
| FG8_3fam_struct + thm_ratio | old | 0.1027 [0.0821, 0.1253] | 1.314 [1.149, 1.483] | 0.442 [0.386, 0.499] | +0.112 (2.738 vs 2.627) | — | — |
| FG8_3fam_struct + thm_ratio | new | 0.0329 [0.0226, 0.0433] | 0.548 [0.408, 0.690] | 0.242 [0.207, 0.280] | -0.102 (4.477 vs 4.578) | — | — |

Cohort Spearman/Pearson for the constant are defined from the two different cohort means in the pooled row only; they are not a quality claim inside one cohort. Exact cohort correlations for the other models are in the JSON.

### Paired differences (row minus column; negative means the row is better)

| Model | vs fold-wise set-aware constant | vs candidate-fsc-v1 (dRPS) | vs FG8_3fam_struct (dRPS) |
| --- | --- | --- | --- |
| candidate-fsc-v1 | dRPS -0.0502 [-0.0726, -0.0290]; dCE -0.305 [-0.486, -0.119]; dTVD -0.147 [-0.193, -0.104] | reference | -0.0001 [-0.0108, +0.0105] |
| FG8_3fam_struct | dRPS -0.0501 [-0.0747, -0.0263]; dCE -0.394 [-0.564, -0.231]; dTVD -0.152 [-0.200, -0.104] | +0.0001 [-0.0105, +0.0108] | reference |
| h4_struct | dRPS -0.0443 [-0.0667, -0.0233]; dCE -0.231 [-0.400, -0.059]; dTVD -0.131 [-0.176, -0.088] | **+0.0059 [+0.0011, +0.0112]** | +0.0059 [-0.0045, +0.0163] |
| FG8_3fam_struct + thm_ratio | dRPS -0.0558 [-0.0800, -0.0329]; dCE -0.432 [-0.597, -0.274]; dTVD -0.165 [-0.212, -0.117] | -0.0056 [-0.0151, +0.0030] | **-0.0057 [-0.0091, -0.0027]** |

`p_ge0` uses the plus-one correction `(1 + count of draws ≥ 0) / 10001`. Against the constant, all four judges have `p_ge0 = 0.0001` on RPS. `h4_struct` versus `candidate-fsc-v1` has `p_ge0 = 0.9928` (almost every draw is worse). `FG8 + thm_ratio` versus `candidate-fsc-v1` has `p_ge0 = 0.1044`. `FG8 + thm_ratio` versus `FG8` has `p_ge0 = 0.0001` on RPS, CE and TVD.

### TRUE/FALSE verdicts (strict)

| Hypothesis | Verdict | Why |
| --- | --- | --- |
| `h4_struct` (drop all 6 H2 calls) clears the fold-wise set-aware constant bar | **TRUE** | `works`: dRPS interval entirely below 0; point CE and TVD also improve. |
| `h4_struct` beats `candidate-fsc-v1` | **FALSE** | It is strictly worse. dRPS `+0.0059 [+0.0011, +0.0112]` lies entirely above 0; CE is also worse (`+0.074 [+0.009, +0.139]`). Dropping H2 is not free on this panel. |
| `h4_struct` beats `FG8_3fam_struct` | **FALSE** | Point RPS is worse (`+0.0059`); the CI includes 0. CE is worse with CI entirely above 0. |
| `FG8_3fam_struct + thm_ratio` clears the constant bar | **TRUE** | `works`: dRPS `-0.0558 [-0.0800, -0.0329]`; CE and TVD intervals also entirely below 0. |
| `FG8_3fam_struct + thm_ratio` beats `candidate-fsc-v1` on RPS | **FALSE** | The point estimate is better (`-0.0056`) and CE versus the candidate has a CI entirely below 0, but the **primary** RPS interval `[-0.0151, +0.0030]` includes 0. That is not a beat under the predeclared rule. |
| `FG8_3fam_struct + thm_ratio` beats `FG8_3fam_struct` | **TRUE** | dRPS `-0.0057 [-0.0091, -0.0027]`; dCE and dTVD intervals also entirely below 0. The gain is almost entirely on the old cohort (`0.1159 → 0.1027`); the new cohort stays at `0.0329`. |
| `candidate-fsc-v1` or `FG8_3fam_struct` already clears the constant bar on this opened panel | **TRUE** | Reproduced from Experiments 29 and 28. They are tied with each other on RPS (`dRPS +0.0001 [-0.0105, +0.0108]`). |
| Any of the above is a sealed Wave-2 confirmation | **FALSE** | The `50` tasks are `DEV_HISTORY_445`. Even a TRUE here is diagnostic history, not Pillar 2B. |

Two critical readings follow, and they should not be softened.

First, `h4_struct` almost removes the old-cohort mean residual (`-0.011` versus `candidate-fsc-v1`'s `+0.186`) and still **loses** on every proper score versus the candidate. That is the same lesson as Experiment 32: a level-bias story is not the remaining error, and dropping useful H2 features to chase a cleaner architecture can make the proper scores worse.

Second, adding `thm_ratio` to FG8 is a genuine, predeclared architecture increment (the column was already in the public structural table; it was not cooked from Experiment 32 residuals). It is a real improvement over FG8 on this panel. It is **not** a demonstrated improvement over the frozen candidate on RPS, and it must not be frozen as a Wave-2 production head on the strength of this opened-panel check alone.

`h4_struct` fold choices: three folds CE, two folds RPS; penalty 0; one fold used mix `0.25` and temperature `1.5`. All five refits converged. `FG8 + thm_ratio` chose the same HPs as FG8 in every fold (CE, `alpha=0.3`, `eta=0`, quadratic term on).

## 4. Experiment 23 triage and Experiment 31/32 verification

Receipt: [results/exp23_triage_and_exp31_32_verification_11-29-2026.md](results/exp23_triage_and_exp31_32_verification_11-29-2026.md).

**Experiment 23.** TinyVeriBench-256 (`expt_v1`) results are present and complete. The VB256 rerun (`expt_v2`) has a complete input import: `256/256` gold files and Python sources, manifest SHA-256 `b2e32dddc306088610152a186fee88c88828f85f2a4ad97215ee64dce80eda21`, and committed sample lists (`30` LLM-sample tasks, `8` shadow targets, `4` IndustrySet extensions). There is **no** committed `results/`, `candidates/`, or gate/judge CSV under `expt_v2_vb256`. Per-task kernel-audit flags are not in the manifest. `results.md` is still marked RUNNING and last updated 11-19-2026 15:50 PT (America/Los_Angeles). The 11-19 checkpoint claimed that generation and the rule-condition gate had been launched; those outputs never landed in this tree. **Experiment 23 cannot be closed from these local files.** Status: `STALLED_INCOMPLETE`.

**Experiments 31 and 32.** Commits `009a49226ed096706c8c73c29607fe751a3abd03`, `d2dc60cd0180d43a215939aca496966ec2d805ed`, and `023569179680bbcdf8a710369ed0f466704620d4` are ancestors of `HEAD` `418443b`. All required README, results, source, candidate, and script files exist. The Experiment 31 PDF starts with a `%PDF` header and is a non-empty archive. The Experiment 32 published old-cohort bias `+0.186` was recomputed from `candidate-fsc-v1` forecasts (10,000 task-cluster draws, seed 20261127) without overwriting Experiment 32 files; the interval includes 0, matching the published falsification of a stable level bias.

## 5. Privacy

A scan of every new Experiment 34 file (scripts, tests, receipts, this report, and the Experiment 02 amendment) found **zero** rater display names, **zero** Experiment 09-style raw private rating tables, and **zero** credential-like strings. The amendment and reports use roster IDs only. The per-artifact forecast file does not include rater IDs or raw ratings. Banned display names and filename stems were loaded in memory for the scan and were not written into any receipt.

## What this does not show

Phase 0 does not open Wave-2, does not freeze a single Wave-2 task count, does not authorize paid API spend, and does not close Experiment 23. It does not produce a new production candidate SHA-256 for Wave-2. Standardizing the `item091`–`item100` harness and repairing `agy_argon` label-in-prompt failure remain Experiment 33 §2.1(4) work, and they need new model calls that this CPU phase deliberately did not make.

**TLDR-end:** [ttj: exp 34 phase 0 results] Amendment locked `DEV_HISTORY_445`; power checks passed (`m=23`, `13/49/234`, 80% power `51` for the 0.0351 effect); `h4_struct` is worse than `candidate-fsc-v1`; `FG8 + thm_ratio` beats `FG8` but not the candidate on the RPS interval; Experiment 23 VB256 is stalled; privacy scan is clean.
