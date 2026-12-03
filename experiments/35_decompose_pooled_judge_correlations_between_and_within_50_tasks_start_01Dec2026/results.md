# Experiment 35 results: Between-cohort versus within-cohort decomposition of pooled correlation (12-01-2026)

**Doc link:** `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/results.md`

**Bottom line (`PASS (diagnostic)` — diagnostic, not confirmation):** On the opened `50`-task (`175`-artifact, `445`-rating) `DEV_HISTORY_445` panel and on the `20`-task (`70`-artifact) `exp27_split` held-out test set, all three pre-registered hypotheses (`H1`, `H2`, `H3`) hold (`10,000` task-cluster bootstrap draws, `seed = 20261127`, `$0.00`, `no model, python on skampere1`, `no DT`, not Lean-checked proofs). On primary proper scoring rules, `candidate-fsc-v1` beats the fold-wise set-aware constant across all `50` tasks (`RPS = 0.0684 [0.0528, 0.0866]` vs `0.1186 [0.0924, 0.1458]`, paired `dRPS = -0.0502 [-0.0726, -0.0290]`; `CE = 1.003` vs `1.308`; `TVD = 0.345` vs `0.492`), while `F8` on the `20` held-out test tasks stays `promising` (`RPS = 0.0737` vs `0.1088`, paired `dRPS = -0.0351 [-0.0764, +0.0020]`). On secondary correlations, a pure binary set-identity indicator $I_{\text{new}} = \mathbf{1}\{\text{set} = \text{new}\}$ with zero within-cohort skill achieves `Spearman = 0.6656 [0.4993, 0.7948]` across `50` tasks and `0.7821 [0.5819, 0.9055]` on the `20` test tasks, reproducing **`85.93%`** of `candidate-fsc-v1`'s pooled Spearman (`0.7746`) and **`89.27%`** of `F8`'s pooled Spearman (`0.8762`) (`H1 = TRUE`). Under exact law-of-total-covariance decomposition, **`50.10%` `[31.73%, 69.12%]`** of `candidate-fsc-v1`'s pooled Pearson covariance (`r_pool = 0.8985 = 0.4502 between + 0.4483 within`) comes purely from the old-versus-new cohort mean gap (`2.627` vs `4.578` on `0..5`). Inside each cohort separately, `candidate-fsc-v1` has positive Spearman excluding `0` (`old`: `0.7937 [0.5973, 0.9189]`; `new`: `0.3830 [0.0361, 0.6624]`, `H2 = TRUE`), yet pooled Spearman inverts `6` of `15` judge pairs relative to `RPS`—ranking `candidate-fsc-v1` **last (`#6` of `6`, `0.7746`)** behind uncalibrated `H2_opus` (`0.8502`, `CE = 4.850`) and `H2_astra` (`0.8026`, `CE = 5.439`) despite `candidate-fsc-v1` ranking **`#2` of `6` on `RPS`** (`H3 = TRUE`). Because `DEV_HISTORY_445` is an already-opened diagnostic panel, these numbers are **diagnostic, not confirmation** and do not establish a trustworthy judge.

- **Pre-registration:** [PREREG.md](PREREG.md) (written before scripts and execution)
- **Raw receipts & plot:** [results/n1_decomposition_12-01-2026.json](results/n1_decomposition_12-01-2026.json), [results/n1_summary_table_12-01-2026.csv](results/n1_summary_table_12-01-2026.csv), [results/fig_n1_between_vs_within.png](results/fig_n1_between_vs_within.png)

## 1. Pre-registered hypotheses and verdicts

| Hypothesis | Rule (from [PREREG.md](PREREG.md)) | Measured value | Verdict |
| --- | --- | --- | --- |
| `H1` | Binary set-only $I_{\text{new}}$ reproduces $\ge 85\%$ of pooled Spearman for `candidate-fsc-v1` (`50` tasks) and `F8` (`20` test tasks) | `candidate-fsc-v1`: `0.6656 / 0.7746 = 85.93%`; `F8`: `0.7821 / 0.8762 = 89.27%` | **TRUE** |
| `H2` | `candidate-fsc-v1` within-cohort Spearman 95% task-bootstrap CI excludes `0` (`lower_95 > 0`) on both `old` and `new` | `old` (`25` tasks, `75` items): `0.7937 [0.5973, 0.9189]`; `new` (`25` tasks, `100` items): `0.3830 [0.0361, 0.6624]` | **TRUE** |
| `H3` | `RPS` ordering matches `dRPS` ordering across `6` 50-task judges, and pooled Spearman disagrees with `RPS` on $\ge 1$ pair | Exact match on `RPS` vs `dRPS` order; **`6` pairwise inversions** between `RPS` and pooled Spearman | **TRUE** |
| **Overall** | Both `H1` and `H2` hold and `100%` completeness gate passes | `H1 = TRUE`, `H2 = TRUE`, `175/175` & `70/70` items (`0` failed/skipped) | **`PASS (diagnostic)`** |

## 2. Primary proper scores and secondary correlation decomposition (`50` tasks, `175` artifacts, `445` ratings)

All intervals use `10,000` task-cluster bootstrap draws (`seed = 20261127`). Lower is better for `RPS`, `CE`, and `TVD`. `Spearman` and `Pearson` are secondary diagnostics only.

| Forecast | Stratum (`tasks / items`) | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | Paired `dRPS` vs Set Const [95% CI] | Bias (`J - H`, `0..5`) | Spearman [95% CI] | Pearson [95% CI] |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `foldwise_pooled_constant` | pooled (`50 / 175`) | 0.1643 [0.1383, 0.1945] | 1.510 [1.331, 1.694] | 0.614 [0.576, 0.654] | +0.0456 [+0.0168, +0.0732] | -0.045 (3.697 vs 3.742) | -0.220 [-0.476, +0.053] | -0.248 [-0.446, -0.015] |
| `foldwise_set_aware_constant` | pooled (`50 / 175`) | 0.1186 [0.0924, 0.1458] | 1.308 [1.089, 1.527] | 0.492 [0.435, 0.550] | reference | -0.025 (3.716 vs 3.742) | 0.430 [0.216, 0.614] | 0.625 [0.463, 0.769] |
| `FG8_3fam_struct + thm_ratio` | pooled (`50 / 175`) | 0.0628 [0.0489, 0.0782] | 0.876 [0.725, 1.029] | 0.328 [0.287, 0.371] | -0.0558 [-0.0800, -0.0329] | -0.010 (3.732 vs 3.742) | 0.866 [0.772, 0.917] | 0.916 [0.851, 0.958] |
| `candidate-fsc-v1` | pooled (`50 / 175`) | 0.0684 [0.0528, 0.0866] | 1.003 [0.804, 1.232] | 0.345 [0.303, 0.388] | -0.0502 [-0.0726, -0.0290] | +0.023 (3.764 vs 3.742) | 0.775 [0.612, 0.881] | 0.898 [0.803, 0.957] |
| `candidate-fsc-v1` | old (`25 / 75`) | 0.1031 [0.0797, 0.1340] | 1.460 [1.168, 1.840] | 0.427 [0.373, 0.483] | -0.0794 [-0.1201, -0.0412] | +0.186 (2.813 vs 2.627) | 0.794 [0.597, 0.919] | 0.813 [0.610, 0.945] |
| `candidate-fsc-v1` | new (`25 / 100`) | 0.0424 [0.0279, 0.0581] | 0.661 [0.472, 0.862] | 0.283 [0.234, 0.336] | -0.0283 [-0.0500, -0.0095] | -0.100 (4.478 vs 4.578) | 0.383 [0.036, 0.662] | 0.827 [0.566, 0.926] |
| `FG8_3fam_struct` | pooled (`50 / 175`) | 0.0685 [0.0526, 0.0865] | 0.914 [0.753, 1.081] | 0.340 [0.297, 0.387] | -0.0501 [-0.0747, -0.0263] | -0.001 (3.741 vs 3.742) | 0.852 [0.758, 0.905] | 0.890 [0.807, 0.943] |
| `h4_struct` (`H2`-free) | pooled (`50 / 175`) | 0.0744 [0.0572, 0.0936] | 1.077 [0.862, 1.306] | 0.361 [0.313, 0.411] | -0.0443 [-0.0667, -0.0233] | +0.005 (3.747 vs 3.742) | 0.800 [0.666, 0.883] | 0.888 [0.798, 0.942] |
| `H2_astra_opus_raw6` | pooled (`50 / 175`) | 0.0962 [0.0691, 0.1264] | 4.024 [2.966, 5.153] | 0.337 [0.262, 0.416] | -0.0224 [-0.0534, +0.0092] | +0.278 (4.020 vs 3.742) | 0.835 [0.720, 0.904] | 0.849 [0.724, 0.926] |
| `H2_opus` (raw 3-call) | pooled (`50 / 175`) | 0.1013 [0.0752, 0.1303] | 4.850 [3.791, 5.939] | 0.369 [0.292, 0.448] | -0.0174 [-0.0482, +0.0141] | +0.310 (4.051 vs 3.742) | 0.850 [0.761, 0.906] | 0.863 [0.772, 0.922] |
| `H2_astra` (raw 3-call) | pooled (`50 / 175`) | 0.1184 [0.0856, 0.1563] | 5.439 [4.227, 6.662] | 0.401 [0.313, 0.489] | -0.0002 [-0.0330, +0.0334] | +0.247 (3.989 vs 3.742) | 0.803 [0.673, 0.885] | 0.787 [0.606, 0.897] |

### Exact Between- vs Within-Cohort Correlation Decomposition (`50` tasks & `20` test tasks)

| Panel & Forecast | Pooled `RPS` | Pooled `CE` | Pooled `TVD` | Set-Only Ratio $R_\rho = \rho(I_{\text{new}}, Y)/\rho_{\text{pool}}$ | Within-Rank Spearman [95% CI] | Old Spearman (`75`/`30` items) | New Spearman (`100`/`40` items) | Pooled Pearson $r_{\text{pool}} = r_{\text{bet}} + r_{\text{win}}$ | Between Covariance Share [95% CI] |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `50t` Binary $I_{\text{new}}$ (set-only) | n/a | n/a | n/a | `1.0000` | undefined (0 within) | undefined | undefined | `0.6561 = 0.6561 + 0.0000` | `1.0000` |
| `50t` `foldwise_set_aware_constant` | 0.1186 | 1.308 | 0.492 | `1.5474` | -0.3568 [-0.5508, -0.1157] | -0.3757 | -0.3420 | `0.6246 = 0.6531 - 0.0286` | `1.0457 [1.0127, 1.0950]` |
| `50t` `FG8_3fam_struct + thm_ratio` | 0.0628 | 0.876 | 0.328 | `0.7685` | 0.7181 [0.5518, 0.8178] | 0.7950 | 0.6558 | `0.9165 = 0.4441 + 0.4724` | `0.4846 [0.3169, 0.6579]` |
| `50t` `candidate-fsc-v1` | 0.0684 | 1.003 | 0.345 | **`0.8593`** | 0.5690 [0.3524, 0.7401] | 0.7937 | 0.3830 | `0.8985 = 0.4502 + 0.4483` | **`0.5010 [0.3173, 0.6912]`** |
| `50t` `FG8_3fam_struct` | 0.0685 | 0.914 | 0.340 | `0.7817` | 0.6847 [0.5049, 0.7971] | 0.7224 | 0.6550 | `0.8897 = 0.4309 + 0.4588` | `0.4843 [0.3232, 0.6502]` |
| `50t` `h4_struct` | 0.0744 | 1.077 | 0.361 | `0.8320` | 0.5750 [0.3680, 0.7282] | 0.7459 | 0.4338 | `0.8875 = 0.4716 + 0.4160` | `0.5313 [0.3577, 0.7078]` |
| `50t` `H2_opus` | 0.1013 | 4.850 | 0.369 | `0.7829` | 0.6917 [0.5376, 0.7974] | 0.7695 | 0.6124 | `0.8628 = 0.3509 + 0.5119` | `0.4067 [0.2396, 0.5908]` |
| `50t` `H2_astra` | 0.1184 | 5.439 | 0.401 | `0.8294` | 0.6404 [0.4342, 0.7900] | 0.6479 | 0.6372 | `0.7872 = 0.3341 + 0.4530` | `0.4245 [0.2393, 0.6324]` |
| `20t` `exp27_set_aware_constant` | 0.1088 | 1.159 | 0.479 | `1.0000` | undefined (0 within) | undefined | undefined | `0.7344 = 0.7344 + 0.0000` | `1.0000` |
| `20t` `F8` (`250` & `254` new ratings*) | 0.0737 | 0.943 | 0.359 | **`0.8927`** | 0.7199 [0.4699, 0.8659] | 0.8932 | 0.5644 | `0.9071 = 0.4159 + 0.4913` | **`0.4585 [0.1939, 0.7434]`** |

*\*Finding on `11-26` (`250` new ratings) versus `11-30` (`254` new ratings):* All `4` ratings added between `11-26` and `11-30` (`item026`, `item043`, `item055`, `item074`, `2` of them in `test`: `176 -> 178` test ratings) were score-`5` responses on items whose empirical histograms were already `100%` `5`s (`'5 5' -> '5 5 5'` and `'5 5 5' -> '5 5 5 5'`), leaving per-artifact `P_i` bit-for-bit identical across all `100` items (`max |P_1130 - P_1126| = 0.0`). (Experiment 27's `11-30` report compared `254` against `11-24` `247`, where `7` edits + `3` additions occurred between `11-24` and `11-26`.)

## 3. Denominators, completeness, and undefined-correlation accounting

- **Completeness:** `175/175` artifacts (`50` tasks: `75` old across `25` tasks / `195` ratings; `100` new across `25` tasks / `250` ratings = `445` ratings) and `70/70` test artifacts (`20` tasks: `30` old / `78` ratings + `40` new / `98` ratings at `11-26`, `100` ratings at `11-30`). **Failed or skipped items/entries (cells): `0` failed, `0` skipped.**
- **Undefined secondary correlation entries (recorded explicitly in JSON/CSV, never dropped):** Within-cohort correlations are mathematically undefined (`nan`, `10,000/10,000` bootstrap draws) for constant-within-cohort baselines (`exp27_set_aware_constant` old/new, `exp27_pooled_constant` pooled/old/new). For every non-constant judge across `50` tasks and `20` test tasks, `0/10,000` bootstrap draws were `nan`. Note that `foldwise_set_aware_constant` on `50` tasks has negative within-cohort correlations (`-0.3757` old, `-0.3420` new) because leave-one-fold-out training means move oppositely to held-out fold means (`between_cov_share = 1.0457`).

## 4. Harness, model, and caveats

- **Analysis execution:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`), `$0.00` spend, `0` model calls.
- **Cached judge provenance:** `H2_astra` (`gpt-6-astra` `high`: OpenAI Responses API on old `75`, Codex CLI on new `100`); `H2_opus` (`claude-opus-5-5`: Vals gateway `max` on old `75`, Claude Code `high` on new `100`); `H3` (`gpt-6-astra` `high`, Codex CLI on `vals-codex`, `20`-task split only); `H4` (`gpt-6-astra` Codex CLI, `gemini-4-argon-high` Antigravity CLI, `claude-opus-5-5` Antigravity `165` + Claude CLI `10`); `candidate-fsc-v1` and `FG8` heads fitted on CPU in Experiments 29 and 34.
- **Caveats:**
  1. **Diagnostic, not confirmation:** All `50` tasks (`DEV_HISTORY_445`) were previously opened in Experiments 27–34; beating the set-aware constant here does **not** make any judge trustworthy.
  2. **Mixed H2 harnesses & ceiling skew:** `H2` mixes API/gateway and CLI harnesses across old and new sets, and `185/250` (`74.0%`) of new ratings are `5`s, which compresses within-new rank variance (`candidate-fsc-v1` new Spearman `0.3830` with wide CI `[0.0361, 0.6624]`).
  3. **No formal verification:** `no DT` (no differential testing) and not Lean-checked proofs; measures human-rating distribution forecasts only.
