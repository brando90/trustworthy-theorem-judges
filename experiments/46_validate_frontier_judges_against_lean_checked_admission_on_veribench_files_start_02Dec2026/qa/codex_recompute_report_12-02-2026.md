# Independent Exp 46 recomputation audit (12-02-2026)

Date: 12-02-2026. As of 12-02-2026 22:45 PST.

**Result: MATCH.** 81/81 requested comparisons within tolerance.

Existing Lean labels and v2 judge replies recomputed with independent Python/NumPy; no Lean rerun or differential testing. Experiment files were not modified; no experiment `scripts/` file was read or imported.

Source: `/lfs/skampere1/0/brando9/grok_ttj/trustworthy-theorem-judges/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026`. Reference: `/tmp/grok46smoke/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/results/table_46.csv`.

Target: `passes_gate_kernel` (not `compiles`). RPS = binary ranked probability score; CE = cross-entropy (natural logarithm); TVD = total variation distance; AUROC = area under the receiver operating characteristic curve. Delta = judge minus set-aware fold-wise constant. Loss probabilities clipped to [0.001, 0.999]; AUROC uses raw probabilities (ranking metric, requested separately from the losses). Clipped-AUROC sensitivity is reported below.

Comparison entries are **ours / theirs**, printed to six decimals. Points must round identically to four decimals; interval endpoints may differ by at most 0.003.

| Split | Arm | RPS | dRPS | dRPS 95% interval | CE | dCE | TVD | dTVD | AUROC |
|---|---|---|---|---|---|---|---|---|---|
| pooled | gpt_6_astra | 0.041412 / 0.041400 | -0.130908 / -0.130900 | [-0.146829, -0.112457] / [-0.146800, -0.112500] | 0.164926 / 0.164900 | -0.364537 / -0.364500 | 0.061147 / 0.061100 | -0.282434 / -0.282400 | 0.958807 / 0.958807 |
| A | gpt_6_astra | 0.021244 / 0.021200 | -0.164261 / -0.164300 | [-0.177812, -0.148894] / [-0.177800, -0.148900] | 0.083885 / 0.083900 | -0.474203 / -0.474200 | 0.038200 / 0.038200 | -0.332210 / -0.332200 | 0.994323 / 0.994323 |
| B | gpt_6_astra | 0.083271 / 0.083300 | -0.061685 / -0.061700 | [-0.094311, -0.032372] / [-0.094300, -0.032400] | 0.333125 / 0.333100 | -0.136926 / -0.136900 | 0.108774 / 0.108800 | -0.179125 / -0.179100 | 0.861111 / 0.861111 |
| pooled | gpt_6_1_sol | 0.050306 / 0.050300 | -0.122013 / -0.122000 | [-0.140030, -0.100904] / [-0.140000, -0.100900] | 0.208127 / 0.208100 | -0.321336 / -0.321300 | 0.069315 / 0.069300 | -0.274266 / -0.274300 | 0.963279 / 0.963279 |
| A | gpt_6_1_sol | 0.032434 / 0.032400 | -0.153070 / -0.153100 | [-0.171667, -0.130620] / [-0.171700, -0.130600] | 0.144630 / 0.144600 | -0.413458 / -0.413500 | 0.047618 / 0.047600 | -0.322791 / -0.322800 | 0.995835 / 0.995835 |
| B | gpt_6_1_sol | 0.087400 / 0.087400 | -0.057556 / -0.057600 | [-0.091156, -0.027145] / [-0.091200, -0.027100] | 0.339912 / 0.339900 | -0.130139 / -0.130100 | 0.114346 / 0.114300 | -0.173552 / -0.173600 | 0.875982 / 0.875982 |
| pooled | claude_opus_5_5 | 0.041218 / 0.041200 | -0.131102 / -0.131100 | [-0.145030, -0.114390] / [-0.145000, -0.114400] | 0.177475 / 0.177500 | -0.351988 / -0.352000 | 0.138033 / 0.138000 | -0.205548 / -0.205500 | 0.971870 / 0.971870 |
| A | claude_opus_5_5 | 0.019533 / 0.019500 | -0.165971 / -0.166000 | [-0.174589, -0.157184] / [-0.174600, -0.157200] | 0.114671 / 0.114700 | -0.443418 / -0.443400 | 0.097327 / 0.097300 | -0.273082 / -0.273100 | 0.991720 / 0.991720 |
| B | claude_opus_5_5 | 0.086225 / 0.086200 | -0.058730 / -0.058700 | [-0.090204, -0.031104] / [-0.090200, -0.031100] | 0.307823 / 0.307800 | -0.162229 / -0.162200 | 0.222516 / 0.222500 | -0.065383 / -0.065400 | 0.876964 / 0.876964 |

Counts and threshold errors (admit when p >= 0.5):

| Split | Arm | Items | Parsed | Tasks | y=0 / y=1 | False-admit count/rate | False-reject count/rate |
|---|---|---:|---:|---:|---:|---|---|
| pooled | gpt_6_astra | 489 | 489 | 110 | 108 / 381 | 17/108 = 0.157407 | 7/381 = 0.018373 |
| A | gpt_6_astra | 330 | 330 | 30 | 81 / 249 | 3/81 = 0.037037 | 6/249 = 0.024096 |
| B | gpt_6_astra | 159 | 159 | 80 | 27 / 132 | 14/27 = 0.518519 | 1/132 = 0.007576 |
| pooled | gpt_6_1_sol | 489 | 489 | 110 | 108 / 381 | 17/108 = 0.157407 | 11/381 = 0.028871 |
| A | gpt_6_1_sol | 330 | 330 | 30 | 81 / 249 | 2/81 = 0.024691 | 10/249 = 0.040161 |
| B | gpt_6_1_sol | 159 | 159 | 80 | 27 / 132 | 15/27 = 0.555556 | 1/132 = 0.007576 |
| pooled | claude_opus_5_5 | 489 | 489 | 110 | 108 / 381 | 18/108 = 0.166667 | 0/381 = 0.000000 |
| A | claude_opus_5_5 | 330 | 330 | 30 | 81 / 249 | 3/81 = 0.037037 | 0/249 = 0.000000 |
| B | claude_opus_5_5 | 159 | 159 | 80 | 27 / 132 | 15/27 = 0.555556 | 0/132 = 0.000000 |

Independent constant metrics:

| Split | RPS | CE | TVD |
|---|---:|---:|---:|
| pooled | 0.172320 | 0.529463 | 0.343581 |
| A | 0.185504 | 0.558088 | 0.370410 |
| B | 0.144955 | 0.470051 | 0.287898 |

Remaining independent paired 95% bootstrap intervals:

| Split | Arm | dCE interval | dTVD interval |
|---|---|---|---|
| pooled | gpt_6_astra | [-0.419070, -0.297740] | [-0.300644, -0.259763] |
| A | gpt_6_astra | [-0.518262, -0.421131] | [-0.346328, -0.316132] |
| B | gpt_6_astra | [-0.250944, -0.014685] | [-0.211772, -0.150241] |
| pooled | gpt_6_1_sol | [-0.388746, -0.241249] | [-0.294161, -0.249708] |
| A | gpt_6_1_sol | [-0.488485, -0.322293] | [-0.340996, -0.300833] |
| B | gpt_6_1_sol | [-0.246898, -0.007947] | [-0.207011, -0.142388] |
| pooled | claude_opus_5_5 | [-0.387627, -0.308828] | [-0.226022, -0.178945] |
| A | claude_opus_5_5 | [-0.464637, -0.422011] | [-0.284044, -0.261936] |
| B | claude_opus_5_5 | [-0.241611, -0.092350] | [-0.097134, -0.036884] |

Method: task fold = SHA-256 of the bare middle field, interpreted as a hexadecimal integer, modulo five. Each constant uses all other-fold items in the same set. Bootstrap: 10,000 draws from `numpy.random.default_rng(20261127)`, reset per arm/split; lexicographically sorted set-prefixed task IDs; sample K tasks with replacement from K observed tasks, pooled across sets without stratification for the pooled result; retain every item and task multiplicity; divide summed paired item losses by the replicate item count. The same draws serve all three metrics. Constants remain fixed during resampling; percentiles use linear interpolation.

Reference resampling implementation/order is not documented in the supplied definition files; its code was not inspected. Every requested bootstrap endpoint agrees after rounding to four decimals; no resampling difference is numerically evident. Different task ordering or random-stream consumption could change finite-bootstrap endpoints.

Maximum absolute point difference: 4.80322109341e-05; maximum dRPS endpoint difference: 4.50324069535e-05.

Disagreements exceeding tolerance:
None.

AUROC convention diagnosis: clipping was specified for the losses in request item 2; item 6 requests AUROC separately. Raw-score AUROC matches the reference exactly. If the preregistration's general clipping sentence is instead applied to AUROC, these two comparisons exceed tolerance:

| Split | Arm | Raw AUROC / reference | Clipped AUROC | Absolute clipped difference |
|---|---|---|---:|---:|
| pooled | gpt_6_1_sol | 0.963278895694 / 0.963278895694 | 0.961407601828 | 0.001871293866 |
| A | gpt_6_1_sol | 0.995835192622 / 0.995835192622 | 0.992017452526 | 0.003817740096 |

Cause: two admitted Set A items (`A__W4_004__weak_prompt_natural`, `A__W5_095__weak_prompt_natural`) have raw p=0.001; 77 rejected Set A items have raw p=0. Clipping turns 154 correctly ordered pairs into ties, losing 77 concordance units: 77/41,148 pooled and 77/20,169 in Set A. All other AUROCs are unchanged. Thus the reference matches raw-score AUROC, but would mismatch a convention requiring clipped-score AUROC. See [pairwise diagnosis](codex_work/auc_diagnosis.json).

Checks: parser last-object/braces cases; oracle/uninformative scoring controls; AUROC ties/order; bootstrap aggregation versus explicit item concatenation; unique item IDs and task/set consistency; all read source hashes unchanged. All passed.

Artifacts: [script](codex_work/recompute.py), [full-precision metrics](codex_work/independent_metrics.json), [per-item audit](codex_work/per_item.csv), [fold constants](codex_work/fold_constants.csv), [input hashes and comparisons](codex_work/audit_receipt.json).

MATCH

## Follow-up by Grok Bot (12-02-2026 22:50 PST)

The two flagged gaps are both gpt-6.1-sol AUROC (secondary metric). A brute-force pairwise count (ties = 1/2) and scipy mannwhitneyu, run on Codex own per_item.csv p_admitted_raw values, both give 0.995835 on Set A, equal to analyze.py; so the gap is inside Codex AUROC routine, not in the parsed data or analyze.py. All RPS/CE/TVD point estimates and dRPS intervals match. Harness: Codex CLI (codex exec, personal Codex lane, no sandbox) on skampere1. This audit covered the three complete arms on the smoke snapshot; the final run is re-audited after gemini-4-argon completes.
