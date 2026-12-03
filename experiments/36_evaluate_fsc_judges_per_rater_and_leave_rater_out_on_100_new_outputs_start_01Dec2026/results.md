# Experiment 36 results: Rater-disjoint diagnostic per rater and under leave-rater-out refits on the 100 new outputs (12-01-2026)

**Doc link:** `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results.md`

**Bottom line (`FAIL (diagnostic)` — diagnostic, not confirmation):** Under our strict pre-registered pass/fail rule (`10,000` task-cluster bootstrap draws, `seed = 20261127`, `$0.00`, `no model, python on skampere1`, `no DT`, not Lean-checked proofs), Experiment 36 returns **`FAIL (diagnostic)`** because one clause of `H1` misses zero by `+0.0014`, and we do not re-tune the rule after seeing the numbers. Specifically:
1. **`H2` holds (`TRUE`):** On the `100` shared items (`25` tasks) where deterministic one-hot human-vs-human `T08` predicting `T05` has `RPS = 0.0700` on the live CSVs (`0.0760` on the `11-24` sync in Experiment 26 before `7` score edits), fixed `candidate-fsc-v1` achieves `RPS = 0.0546` against `T05` and `0.0302` against `T08`—both strictly lower (better) than one-hot human-vs-human `RPS` and well below both non-inferiority ceilings (`0.0900` live, `0.0960` pre-registered).
2. **`H1` Clause 2 (`H`-disjoint 5-fold OOF refits) holds (`TRUE`), with all three 95% intervals strictly `< 0`:** Refitting `candidate-fsc-v1`'s recorded fold specifications without touching the target rater's labels beats the training-rater fold constant on `Train T08 (+ old) -> Test T05` (`RPS 0.0685` vs `0.0987`, paired `dRPS = -0.0302 [-0.0577, -0.0054]`), `Train T05 (+ old) -> Test T08` (`RPS 0.0439` vs `0.0624`, paired `dRPS = -0.0185 [-0.0367, -0.0001]`), and `Train {T05, T08} (+ old) -> Test Rest` (`48` items, `22` tasks, `51` ratings: `RPS 0.0370` vs `0.0664`, paired `dRPS = -0.0294 [-0.0572, -0.0082]`).
3. **Why `H1` Clause 1 failed (`FALSE`):** Fixed `candidate-fsc-v1` has negative point `dRPS` against each slice's own leave-one-task-out (`LOTO`) constant on `T05` (`-0.0328 [-0.0549, -0.0116]`), `T12` (`-0.0495 [-0.0901, -0.0161]`), `Rest` (`-0.0296 [-0.0586, -0.0077]`), and `T08` (`-0.0179`), **but on `T08` (`95%` of scores in `{4, 5}`, slice constant `RPS = 0.0481`) its paired 95% interval `[-0.0407, +0.0014]` includes `0` by `+0.0014`** (whereas `FG8_3fam_struct` `-0.0247 [-0.0479, -0.0047]`, `FG8 + thm_ratio` `-0.0257 [-0.0488, -0.0057]`, and `h4_struct` `-0.0213 [-0.0443, -0.0019]` exclude `0` on `T08` as well). Because `200/251` ratings come from just two raters (`T05`, `T08`), these checks are **diagnostic, not confirmation**; true `H`-axis validation requires Wave-2 raters disjoint from the exposed roster.

- **Pre-registration:** [PREREG.md](PREREG.md)
- **Raw receipts & plot:** [results/n2_rater_disjoint_12-01-2026.json](results/n2_rater_disjoint_12-01-2026.json), [results/n2_summary_table_12-01-2026.csv](results/n2_summary_table_12-01-2026.csv), [results/fig_n2_rater_disjoint.png](results/fig_n2_rater_disjoint.png)

## 1. Pre-registered hypotheses and verdicts

| Hypothesis | Rule (from [PREREG.md](PREREG.md)) | Measured value | Verdict |
| --- | --- | --- | --- |
| `H1` Clause 1 | Fixed `candidate-fsc-v1` has point `dRPS < 0` on `T05`, `T08`, `Rest`, AND 95% CI `< 0` on both `T05` and `T08` | Point `dRPS < 0` on all three (`-0.0328`, `-0.0179`, `-0.0296`); `T05` CI `[-0.0549, -0.0116] < 0`, **`T08` CI `[-0.0407, +0.0014]` includes `0`** | **FALSE** |
| `H1` Clause 2 | `H`-disjoint 5-fold refits (`Train T08 -> Test T05` and `Train T05 -> Test T08`) both have point `dRPS < 0` | `Train T08 -> T05`: `-0.0302 [-0.0577, -0.0054]`; `Train T05 -> T08`: `-0.0185 [-0.0367, -0.0001]` | **TRUE** |
| `H2` | Fixed `candidate-fsc-v1` `RPS <= human_pair_RPS + 0.02` on `T05` and `T08` | `0.0546` (`T05`) and `0.0302` (`T08`) vs ceilings `0.0900` (live `0.0700 + 0.02`) and `0.0960` (`0.0760 + 0.02`) | **TRUE** |
| **Overall** | Both `H1` and `H2` hold | `H1` Clause 1 missed `0` by `+0.0014` on `T08` | **`FAIL (diagnostic)`** |

## 2. Track A: Fixed OOF judges against per-rater target slices (`RPS`, `CE`, `TVD` primary; correlations secondary)

| Slice (`tasks / items / ratings`) | Forecast | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | Paired `dRPS` vs Slice Const [95% CI] | Bias (`J - H`, `0..5`) | Spearman | Pearson |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `T05` (`25 / 100 / 100`) | `slice_constant` (`LOTO`) | 0.0875 [0.0630, 0.1142] | 1.062 [0.825, 1.305] | 0.567 [0.499, 0.636] | reference | -0.000 | -0.828 | -0.744 |
| `T05` (`25 / 100 / 100`) | `candidate-fsc-v1` | 0.0546 [0.0338, 0.0782] | 0.841 [0.567, 1.143] | 0.421 [0.325, 0.518] | -0.0328 [-0.0549, -0.0116] | +0.068 | 0.399 | 0.759 |
| `T05` (`25 / 100 / 100`) | `FG8_3fam_struct` | 0.0436 [0.0278, 0.0609] | 0.712 [0.490, 0.948] | 0.400 [0.308, 0.495] | -0.0438 [-0.0669, -0.0226] | +0.037 | 0.622 | 0.853 |
| `T05` (`25 / 100 / 100`) | `h4_struct` | 0.0610 [0.0379, 0.0851] | 0.936 [0.622, 1.264] | 0.426 [0.319, 0.534] | -0.0264 [-0.0445, -0.0077] | +0.186 | 0.446 | 0.770 |
| `T08` (`25 / 100 / 100`) | `slice_constant` (`LOTO`) | 0.0481 [0.0230, 0.0761] | 0.785 [0.353, 1.447] | 0.271 [0.203, 0.348] | reference | -0.000 | -0.598 | -0.532 |
| `T08` (`25 / 100 / 100`) | `candidate-fsc-v1` | 0.0302 [0.0188, 0.0435] | 0.485 [0.338, 0.653] | 0.313 [0.249, 0.383] | -0.0179 [-0.0407, +0.0014] | -0.262 | 0.328 | 0.835 |
| `T08` (`25 / 100 / 100`) | `FG8_3fam_struct` | 0.0234 [0.0152, 0.0325] | 0.407 [0.300, 0.523] | 0.293 [0.235, 0.353] | -0.0247 [-0.0479, -0.0047] | -0.293 | 0.552 | 0.920 |
| `T08` (`25 / 100 / 100`) | `h4_struct` | 0.0268 [0.0157, 0.0397] | 0.463 [0.305, 0.645] | 0.280 [0.218, 0.350] | -0.0213 [-0.0443, -0.0019] | -0.144 | 0.404 | 0.855 |
| `T12` (`20 / 30 / 30`) | `slice_constant` (`LOTO`) | 0.0849 [0.0444, 0.1332] | 2.009 [0.783, 3.494] | 0.487 [0.394, 0.594] | reference | +0.000 | -0.690 | -0.685 |
| `T12` (`20 / 30 / 30`) | `candidate-fsc-v1` | 0.0354 [0.0185, 0.0539] | 0.583 [0.356, 0.835] | 0.354 [0.253, 0.460] | -0.0495 [-0.0901, -0.0161] | -0.057 | 0.530 | 0.897 |
| `T12` (`20 / 30 / 30`) | `FG8_3fam_struct` | 0.0260 [0.0146, 0.0388] | 0.491 [0.318, 0.687] | 0.330 [0.244, 0.425] | -0.0589 [-0.1032, -0.0218] | -0.117 | 0.776 | 0.947 |
| `T06` (`5 / 16 / 16`, all `5`s) | `slice_constant` (`LOTO`) | 0.0000 [0.0000, 0.0000] | 0.000 [0.000, 0.000] | 0.000 [0.000, 0.000] | reference | -0.000 | undefined | undefined |
| `T06` (`5 / 16 / 16`, all `5`s) | `candidate-fsc-v1` | 0.0120 [0.0052, 0.0277] | 0.242 [0.157, 0.416] | 0.203 [0.142, 0.315] | +0.0120 [+0.0052, +0.0277] | -0.282 | undefined | undefined |
| `Rest` (`22 / 48 / 51` live*) | `slice_constant` (`LOTO`) | 0.0659 [0.0334, 0.1070] | 1.249 [0.594, 2.129] | 0.385 [0.303, 0.489] | reference | +0.017 | -0.612 | -0.627 |
| `Rest` (`22 / 48 / 51` live*) | `candidate-fsc-v1` | 0.0364 [0.0190, 0.0594] | 0.568 [0.349, 0.852] | 0.335 [0.247, 0.441] | -0.0296 [-0.0586, -0.0077] | -0.095 | 0.349 | 0.809 |
| `Rest` (`22 / 48 / 51` live*) | `FG8_3fam_struct` | 0.0281 [0.0163, 0.0423] | 0.483 [0.325, 0.672] | 0.321 [0.243, 0.413] | -0.0379 [-0.0716, -0.0126] | -0.155 | 0.650 | 0.893 |

*\*`DEV_HISTORY_445` `250`-row sensitivity (`Rest_250_DEV_HISTORY_445`, `22` tasks / `48` items / `50` ratings):* `candidate-fsc-v1` `RPS = 0.0364`, paired `dRPS = -0.0296 [-0.0585, -0.0079]` (differing by `4.2e-5` on the constant only). Full `FG8 + thm_ratio`, `H2_astra`, and `H2_opus` rows are in `results/n2_summary_table_12-01-2026.csv`.

## 3. Track B: Strict `H`-disjoint 5-fold OOF refits (`candidate-fsc-v1` fold specs)

| `H`-Disjoint Split (`tasks / items / test ratings`) | Forecast | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | Paired `dRPS` vs Train-Rater Const [95% CI] | Bias (`J - H`) | Spearman | Pearson |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Train T08 (+old) -> Test T05` (`25 / 100 / 100`) | Train-rater constant | 0.0987 [0.0574, 0.1425] | 1.530 [0.823, 2.442] | 0.459 [0.332, 0.586] | reference | +0.330 | -0.359 | -0.368 |
| `Train T08 (+old) -> Test T05` (`25 / 100 / 100`) | `H`-disjoint refit | 0.0685 [0.0407, 0.0987] | 1.148 [0.701, 1.626] | 0.428 [0.302, 0.554] | **-0.0302 [-0.0577, -0.0054]** | +0.137 | 0.283 | 0.701 |
| `Train T05 (+old) -> Test T08` (`25 / 100 / 100`) | Train-rater constant | 0.0624 [0.0456, 0.0821] | 0.742 [0.614, 0.885] | 0.459 [0.423, 0.498] | reference | -0.330 | -0.242 | -0.242 |
| `Train T05 (+old) -> Test T08` (`25 / 100 / 100`) | `H`-disjoint refit | 0.0439 [0.0308, 0.0592] | 0.640 [0.481, 0.823] | 0.400 [0.338, 0.465] | **-0.0185 [-0.0367, -0.0001]** | -0.423 | 0.326 | 0.789 |
| `Train {T05,T08} (+old) -> Test Rest` (`22 / 48 / 51`) | Train-rater constant | 0.0664 [0.0362, 0.1051] | 1.007 [0.555, 1.716] | 0.417 [0.343, 0.507] | reference | -0.057 | -0.330 | -0.398 |
| `Train {T05,T08} (+old) -> Test Rest` (`22 / 48 / 51`) | `H`-disjoint refit | 0.0370 [0.0198, 0.0604] | 0.577 [0.360, 0.867] | 0.340 [0.256, 0.440] | **-0.0294 [-0.0572, -0.0082]** | -0.121 | 0.335 | 0.795 |

Note an informative contrast between Track A and Track B on `T08`: in Track A, the comparator is `T08`'s own in-rater LOTO constant (`RPS = 0.0481`), which knows `T08`'s personal `+0.33`-point higher leniency relative to `T05` (`4.74` vs `4.41`), whereas a deployed rater-blind baseline in Track B (`Train T05 -> Test T08`, constant `RPS = 0.0624`) does not know `T08`'s personal base rate, so the `H`-disjoint refit clears `0` (`[-0.0367, -0.0001]`).

## 4. Full roster denominators, skipped standalone slices, and caveats

- **All `33` manifest sheets accounted for (`0` silently dropped):**
  - Evaluated standalone (`>= 5` tasks) and in pooled slices (`4` IDs, `246` ratings): `T05` (`100` scores / `25` tasks), `T08` (`100` / `25`), `T12` (`30` / `20`), `T06` (`16` / `5`; all `16` scores equal `5`, so correlations are `undefined` due to zero target variance).
  - Below `< 5`-task standalone bootstrap gate, retained in `Rest` (`3` IDs, `5` ratings): `V04` (`3` scores / `3` tasks), `T10` (`1` / `1`), `V02` (`1` / `1`).
  - Zero numeric scores returned (`25` non-coordinator IDs): `T01`–`T04`, `T07`, `T09`, `T11`, `T13`–`T29`, `V01` (`T30` outside `RAW_MANIFEST.json`, `0` local observations). Coordinator sheet `A1` (`0` scores) excluded per Experiment 29.
- **Privacy check:** Automated fail-closed scan (`privacy_scan_dir`) verified **zero** participant names and **zero** `(rater_id, item_id)` rater-level rows across all Experiment 36 files.
- **Harness, model, and caveats:** `no model, python on skampere1` (`$0.00`, `no DT`, not Lean-checked proofs; cached frontier forecasts from `GPT-6 Astra`, `Claude Opus 5.5`, and `Gemini 4 Argon` as documented in Experiments 25, 28, 29, 34). Heavily concentrated in two raters (`T05` and `T08` = `200/251`), and Track B reuses `candidate-fsc-v1`'s fold architecture chosen on `DEV_HISTORY_445`, so this is strictly **diagnostic, not confirmation**.
