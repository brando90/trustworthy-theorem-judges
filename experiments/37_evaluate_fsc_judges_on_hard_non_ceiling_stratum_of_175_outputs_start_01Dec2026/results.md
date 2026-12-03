# Experiment 37 results: Evaluate FSC judges on the hard non-ceiling stratum of the 175 outputs chosen without ratings (12-01-2026)

**Doc link:** `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/results.md`

**Bottom line (`PASS (diagnostic, exploratory)` — diagnostic, not confirmation):** Both pre-registered hypotheses (`H1` and `H2`) hold (`10,000` task-cluster bootstrap draws, `seed = 20261127`, `$0.00`, `no model, python on skampere1`, `no DT`, not Lean-checked proofs). When the `100` new frontier artifacts are stratified **without using any human rating values** via the Experiment 30 six-judge rank score:
1. **`New Top-25 Hard` (`11` tasks, `25` items, `61` ratings; only `21/61 = 34.43%` fives vs `74.0%` cohort-wide):** `candidate-fsc-v1` beats `foldwise_set_aware_constant` across all three proper scores with 95% task-cluster bootstrap intervals strictly `< 0`: `RPS = 0.0834 [0.0590, 0.1143]` vs `0.1627 [0.1034, 0.2193]` (paired **`dRPS = -0.0793 [-0.1357, -0.0243]`**, `H1 = TRUE`), `CE = 1.194` vs `1.913` (`dCE = -0.718 [-1.220, -0.206]`), and `TVD = 0.431` vs `0.567` (`dTVD = -0.136 [-0.221, -0.048]`). Pure all-frontier `FG8_3fam_struct` reaches `RPS = 0.0567 [0.0459, 0.0658]` (`dRPS = -0.1061 [-0.1597, -0.0504]`). Dropping the `0.5 / (1 + n_ratings)` count bonus selects the **exact same `25` items** (`100%` overlap), and the `11-30` `254`-rating sync gives identical numbers to 6 decimals. Against a **cheating oracle within-stratum LOTO constant** (`RPS = 0.1248`, which peeks at human ratings to learn that `New Top-25` is `34.43%` fives), `candidate-fsc-v1` is still `-0.0413` better by point estimate, though that harsher 11-task interval `[-0.0849, +0.0066]` includes `0` (`FG8_3fam_struct` beats the oracle stratum constant by `-0.0681`).
2. **`New Bottom-25 Ceiling` (`14` tasks, `25` items, `70` ratings; `66/70 = 94.29%` fives):** Both `candidate-fsc-v1` (`RPS = 0.0150`) and `foldwise_set_aware_constant` (`0.0224`) sit near the `0.0` floor, compressing the gain by `10.6x` (`dRPS = -0.0075 [-0.0119, -0.0035]`, `H2 = TRUE`).
3. **Important old-cohort contrast (not hidden):** On `Old_T1_Hard25` (`15` tasks, `25` items, `65` ratings, highest `H3`-free 5-judge uncertainty on the old set), `candidate-fsc-v1`'s paired `dRPS = -0.0268 [-0.0851, +0.0312]` **includes `0`** (only `FG8_3fam_struct + thm_ratio` excludes `0` there at `-0.0566 [-0.1058, -0.0108]`), whereas `candidate-fsc-v1` wins strongly on `Old_T2_Mid25` (`-0.0885 [-0.1473, -0.0440]`) and `Old_T3_LowUncert25` (`-0.1228 [-0.1890, -0.0640]`). On `Pooled_Hard50` (`New Top-25 + Old T1`, `26` tasks, `50` items, `126` ratings, `20.63%` fives), `candidate-fsc-v1` clears `0` (`dRPS = -0.0530 [-0.0940, -0.0109]`). Because `New Top-25` spans only `11` tasks (`61` ratings) on an opened panel (`DEV_HISTORY_445`), this result is **diagnostic and exploratory, not confirmation**.

- **Pre-registration:** [PREREG.md](PREREG.md)
- **Raw receipts & plot:** [results/n4_hard_stratum_12-01-2026.json](results/n4_hard_stratum_12-01-2026.json), [results/n4_summary_table_12-01-2026.csv](results/n4_summary_table_12-01-2026.csv), [results/fig_n4_hard_vs_ceiling.png](results/fig_n4_hard_vs_ceiling.png)

## 1. Pre-registered hypotheses and verdicts

| Hypothesis | Rule (from [PREREG.md](PREREG.md)) | Measured value | Verdict |
| --- | --- | --- | --- |
| `H1` | On rating-free `New Top-25` (`25` items), `candidate-fsc-v1` has paired `dRPS` 95% CI `< 0` and point `dCE <= 0`, `dTVD <= 0` vs `foldwise_set_aware_constant` | `dRPS = -0.0793 [-0.1357, -0.0243]`, `dCE = -0.718`, `dTVD = -0.136` | **TRUE** |
| `H2` | On `New Bottom-25`, `candidate-fsc-v1` `RPS <= 0.030` and `|dRPS(Bottom-25)| < |dRPS(Top-25)|` | `RPS = 0.0150 <= 0.030`, `|-0.0075| < |-0.0793|` (note: CI `[-0.0119, -0.0035]` stays slightly `< 0`) | **TRUE** |
| **Overall** | Both `H1` and `H2` hold and `100%` completeness passes | `100/100` new + `75/75` old items (`0` failed/skipped) | **`PASS (diagnostic, exploratory)`** |

## 2. Stratified evaluation across New and Old cohorts (`RPS`, `CE`, `TVD` primary; correlations secondary)

| Stratum (`tasks / items / ratings`, `% 5s`) | Forecast | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | Paired `dRPS` vs Set Const [95% CI] | `dRPS` vs Oracle Stratum Const | Spearman | Pearson |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `New_Top25_Hard` (`11 / 25 / 61`, `34.4%`) | `foldwise_set_aware_constant` | 0.1627 [0.1034, 0.2193] | 1.913 [1.335, 2.389] | 0.567 [0.420, 0.713] | reference | +0.0379 | -0.295 | -0.291 |
| `New_Top25_Hard` (`11 / 25 / 61`, `34.4%`) | `oracle_within_stratum_loto` | 0.1248 [0.0956, 0.1601] | 1.573 [1.267, 1.899] | 0.531 [0.448, 0.620] | -0.0379 [-0.0790, +0.0095] | reference | -0.607 | -0.593 |
| `New_Top25_Hard` (`11 / 25 / 61`, `34.4%`) | `candidate-fsc-v1` | 0.0834 [0.0590, 0.1143] | 1.194 [0.899, 1.560] | 0.431 [0.329, 0.545] | **-0.0793 [-0.1357, -0.0243]** | -0.0413 [-0.0849, +0.0066] | 0.462 | 0.790 |
| `New_Top25_Hard` (`11 / 25 / 61`, `34.4%`) | `FG8_3fam_struct` | 0.0567 [0.0459, 0.0658] | 0.896 [0.763, 1.010] | 0.332 [0.278, 0.400] | **-0.1061 [-0.1597, -0.0504]** | -0.0681 | 0.867 | 0.937 |
| `New_Top25_Hard` (`11 / 25 / 61`, `34.4%`) | `h4_struct` | 0.0893 [0.0641, 0.1156] | 1.328 [0.983, 1.700] | 0.449 [0.336, 0.564] | -0.0734 [-0.1233, -0.0225] | -0.0355 | 0.638 | 0.837 |
| `New_Mid50` (`24 / 50 / 119`, `82.4%`) | `foldwise_set_aware_constant` | 0.0490 [0.0271, 0.0835] | 0.643 [0.453, 0.876] | 0.305 [0.266, 0.358] | reference | +0.0022 | -0.161 | -0.249 |
| `New_Mid50` (`24 / 50 / 119`, `82.4%`) | `candidate-fsc-v1` | 0.0357 [0.0196, 0.0541] | 0.568 [0.355, 0.820] | 0.261 [0.209, 0.321] | -0.0133 [-0.0467, +0.0042] | -0.0111 | 0.090 | 0.785 |
| `New_Bottom25_Ceiling` (`14 / 25 / 70`, `94.3%`) | `foldwise_set_aware_constant` | 0.0224 [0.0163, 0.0295] | 0.400 [0.310, 0.509] | 0.257 [0.238, 0.279] | reference | +0.0107 | -0.038 | 0.002 |
| `New_Bottom25_Ceiling` (`14 / 25 / 70`, `94.3%`) | `candidate-fsc-v1` | 0.0150 [0.0068, 0.0250] | 0.314 [0.180, 0.485] | 0.180 [0.148, 0.215] | -0.0075 [-0.0119, -0.0035] | +0.0032 | 0.372 | 0.342 |
| `Old_T1_Hard25` (`15 / 25 / 65`, `7.7%`) | `foldwise_set_aware_constant` | 0.1780 [0.1373, 0.2281] | 1.836 [1.649, 2.079] | 0.663 [0.598, 0.738] | reference | +0.0044 | -0.369 | -0.588 |
| `Old_T1_Hard25` (`15 / 25 / 65`, `7.7%`) | `candidate-fsc-v1` | 0.1512 [0.0964, 0.2359] | 2.091 [1.392, 3.121] | 0.518 [0.402, 0.646] | -0.0268 [-0.0851, +0.0312] | -0.0225 | 0.498 | 0.441 |
| `Old_T1_Hard25` (`15 / 25 / 65`, `7.7%`) | `FG8_3fam_struct + thm_ratio` | 0.1214 [0.0873, 0.1658] | 1.414 [1.195, 1.662] | 0.468 [0.376, 0.564] | **-0.0566 [-0.1058, -0.0108]** | -0.0523 | 0.672 | 0.630 |
| `Old_T2_Mid25` (`17 / 25 / 64`, `12.5%`) | `candidate-fsc-v1` | 0.0804 [0.0651, 0.0978] | 1.198 [0.998, 1.409] | 0.383 [0.311, 0.466] | **-0.0885 [-0.1473, -0.0440]** | -0.0825 | 0.888 | 0.925 |
| `Old_T3_LowUncert25` (`15 / 25 / 66`, `13.6%`) | `candidate-fsc-v1` | 0.0777 [0.0589, 0.0981] | 1.090 [0.867, 1.316] | 0.379 [0.312, 0.438] | **-0.1228 [-0.1890, -0.0640]** | -0.1349 | 0.886 | 0.947 |
| `Pooled_Hard50` (`26 / 50 / 126`, `20.6%`) | `candidate-fsc-v1` | 0.1173 [0.0842, 0.1651] | 1.643 [1.225, 2.233] | 0.474 [0.393, 0.563] | **-0.0530 [-0.0940, -0.0109]** | -0.0653 | 0.693 | 0.739 |

On the `20`-task `exp27_split` held-out test subset restricted to `New Top-25` (`4` tasks, `9` items, `9/22 = 40.9%` fives), `F8` achieves `RPS = 0.0602` vs `0.1483` (`dRPS = -0.0881 [-0.2241, +0.0118]`, wide 4-task interval); on `Test_Pooled_Hard_Subset` (`8` tasks, `17` items, `9/44 = 20.5%` fives), `F8` achieves `RPS = 0.0858` vs `0.1695` (`dRPS = -0.0838 [-0.1745, -0.0032]`).

## 3. Denominators, undefined-correlation entries, and caveats

- **Completeness:** `100/100` new artifacts (`25 + 50 + 25`, `250` ratings) and `75/75` old artifacts (`25 + 25 + 25`, `195` ratings). **Failed or skipped items/entries (cells): `0` failed, `0` skipped.** On `New_Bottom25_Ceiling`, raw `H2_astra` and `H2_opus` predict `5.0` on all `25` items (`zero forecast variance`), so their secondary correlations are explicitly recorded as `undefined`.
- **Harness, model, and caveats:** `no model, python on skampere1` (`$0.00`, `no DT`, not Lean-checked proofs; cached frontier forecasts from `GPT-6 Astra`, `Claude Opus 5.5`, and `Gemini 4 Argon`).
  1. **Exploratory & diagnostic, not confirmation:** All `175` items belong to `DEV_HISTORY_445`, and `New_Top25_Hard` contains only `11` distinct tasks (`61` ratings).
  2. **Selection uses the same judge pool's disagreement:** Although the stratifier uses **zero human rating values**, conditioning on low ensemble ceiling mass selects items where the judges predict `< 5`, so comparing against the **cohort-wide** constant (`74%` fives) reflects both real item difficulty (`34.4%` fives) and ensemble stratification; against the **oracle within-stratum constant** (`0.1248`), `candidate-fsc-v1`'s gain narrows to `-0.0413 [-0.0849, +0.0066]`.
