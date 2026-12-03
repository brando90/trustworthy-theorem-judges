# Experiment 42 results: Leave-one-judge-out and leave-one-feature-out ablation of `candidate-fsc-v1` on 175 outputs (12-02-2026)

**Doc link:** `experiments/42_leave_one_judge_and_feature_out_ablation_of_candidate_fsc_v1_start_02Dec2026/results.md`

**Bottom line (`PASS — NO SINGLE INPUT CARRIES THE RESULT (diagnostic)` — diagnostic, not confirmation):** No single input feature and no single frontier LLM family carries `candidate-fsc-v1`'s constant-beating result (`10,000` task-cluster bootstrap draws, `seed = 20261127`, `$0.00`, `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `no DT`, not Lean-checked proofs). Specifically:
1. **`H1` holds (`TRUE`) — `9/9` single-input leave-one-out (`LOO`) refits and `3/3` leave-one-judge-family-out refits still beat `foldwise_set_aware_constant` across all `50` tasks (`175` artifacts), with `70/70` fold refits converging cleanly (`0` unconverged folds):** Pooled `RPS` across all `9` single-input LOOs ranges tightly from `0.0678` (`drop_excess_thm_log`) to `0.0729` (`drop_thm_ratio`, paired `dRPS` vs set-aware constant `-0.0457 [-0.0684, -0.0239]`), versus `0.0684` (`-0.0502 [-0.0726, -0.0290]`) for full `candidate-fsc-v1` and `0.1186` for `foldwise_set_aware_constant`. Removing an entire vendor model family (`{astra, h4_astra}`, `{opus, h4_opus}`, or `{h4_argon}`) keeps pooled `RPS` at `0.0686` (`dRPS = -0.0500 [-0.0717, -0.0299]`), `0.0689` (`-0.0498 [-0.0722, -0.0284]`), and `0.0693` (`-0.0493 [-0.0714, -0.0287]`).
2. **`0/9` single inputs and `0/3` model families cause a statistically separated pooled `RPS` loss when dropped (`H3` attribution):** Because the three frontier families and structural features provide strong redundancy, every single-input `dRPS(ablated - full)` `95%` task-cluster CI on the `50`-task pooled panel includes `0`. The two largest point degradations are `drop_thm_ratio` (`+0.0045 [-0.0003, +0.0096]`, driven entirely by the `old` cohort where `+0.0104 [+0.0009, +0.0202]` excludes `0`, vs `+0.0001` on `new`) and `drop_astra` (`+0.0030 [-0.0001, +0.0067]`), followed by `drop_h4_argon` (`+0.0009 [-0.0015, +0.0032]`) and `drop_opus` (`+0.0006 [-0.0004, +0.0017]`).
3. **`H2` holds (`TRUE`) — Frontier LLM judges carry the core signal; structural counts alone fail the constant bar:** Dropping all `4` structural features (`judges_only_5`: `RPS = 0.0758`, `dRPS` vs constant `-0.0429 [-0.0679, -0.0184]`) still beats `foldwise_set_aware_constant` on `pooled`, `old`, and `new`, whereas dropping all `5` LLM judge inputs (`structural_only_4`: `RPS = 0.1035`, `dRPS` vs full **`+0.0351 [+0.0114, +0.0600]`**) loses most of the gain, **fails** to beat `foldwise_set_aware_constant` on `pooled` (`-0.0152 [-0.0378, +0.0058]`), `old` (`-0.0362 [-0.0850, +0.0107]`), and `new` (`+0.0006 [-0.0082, +0.0088]`, `Spearman = 0.037`), and proves `candidate-fsc-v1` is not a disguised theorem-count heuristic. All `50` tasks belong to opened `DEV_HISTORY_445`, so these ablations are **diagnostic, not confirmation**.

- **Pre-registration & Amendment 1:** [PREREG.md](PREREG.md)
- **Receipts & plot:** [results/exp42_ablation_12-02-2026.json](results/exp42_ablation_12-02-2026.json), [results/exp42_ablation_summary_12-02-2026.csv](results/exp42_ablation_summary_12-02-2026.csv), [results/fig_exp42_ablation.png](results/fig_exp42_ablation.png)

## 1. Pre-registered hypotheses and verdicts

| Hypothesis | Rule (from [PREREG.md](PREREG.md)) | Measured value | Verdict |
| --- | --- | --- | --- |
| `H1` | All `9` single-input LOOs and all `3` model-family LOOs beat `foldwise_set_aware_constant` on `pooled` (`dRPS` 95% CI `< 0`, `dCE <= 0`, `dTVD <= 0`) | `9/9` single-input LOOs pass (worst upper bound `-0.0239` on `drop_thm_ratio`); `3/3` family LOOs pass (`-0.0299`, `-0.0284`, `-0.0287`) | **TRUE** |
| `H2` | Dropping all `5` LLM judges (`structural_only_4`) has `dRPS(ablated - full)` 95% CI strictly `> 0` | `+0.0351 [+0.0114, +0.0600]` (`RPS 0.1035` vs `0.0684`) | **TRUE** |
| `H3` (attribution) | Identify inputs with `dRPS(ablated - full)` 95% CI `> 0`; rank single inputs by `dRPS` loss | `0/9` single inputs exclude `0` on `pooled`; top losses are `drop_thm_ratio` (`+0.0045 [-0.0003, +0.0096]`, `old` `+0.0104 [+0.0009, +0.0202]`) and `drop_astra` (`+0.0030 [-0.0001, +0.0067]`) | **Measured** |
| **Overall** | `H1` and `H2` hold + `SciPy` refit alignment passes (`6.09e-06 < 1e-5` on `RPS`) | `H1 = TRUE`, `H2 = TRUE`, `70/70` fold fits converged | **`PASS — NO SINGLE INPUT CARRIES THE RESULT (diagnostic)`** |

## 2. Pooled `50`-task (`175`-artifact, `445`-rating) leave-one-out ablation panel (`RPS`, `CE`, `TVD` primary; correlations secondary)

| Condition (`50` tasks, `175` items) | Dropped Input(s) | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | `dRPS` vs Set Const [95% CI] | `dRPS` vs Full [95% CI] | Spearman [95% CI] | Pearson [95% CI] |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `foldwise_set_aware_constant` | baseline | 0.1186 [0.0924, 0.1458] | 1.308 [1.089, 1.527] | 0.492 [0.435, 0.550] | reference | +0.0502 [+0.0290, +0.0726] | 0.430 [0.216, 0.614] | 0.625 [0.463, 0.769] |
| `published_candidate_fsc_v1` (`SciPy 1.18.1`) | none (receipt) | 0.0684 [0.0528, 0.0866] | 1.003 [0.804, 1.232] | 0.345 [0.303, 0.388] | -0.0502 [-0.0726, -0.0290] | +0.0000 [-0.0000, +0.0000] | 0.775 [0.612, 0.881] | 0.898 [0.803, 0.957] |
| `full_candidate_fsc_v1` (`SciPy 1.17.1` refit) | none (9 inputs) | 0.0684 [0.0528, 0.0866] | 1.003 [0.804, 1.232] | 0.345 [0.303, 0.388] | -0.0502 [-0.0726, -0.0290] | reference | 0.774 [0.611, 0.881] | 0.899 [0.803, 0.957] |
| `drop_thm_ratio` | `thm_ratio` | 0.0729 [0.0561, 0.0931] | 1.028 [0.823, 1.269] | 0.357 [0.312, 0.403] | -0.0457 [-0.0684, -0.0239] | +0.0045 [-0.0003, +0.0096] | 0.784 [0.637, 0.879] | 0.874 [0.752, 0.945] |
| `drop_astra` | `astra` (H2) | 0.0715 [0.0557, 0.0898] | 1.060 [0.852, 1.292] | 0.362 [0.320, 0.406] | -0.0472 [-0.0681, -0.0273] | +0.0030 [-0.0001, +0.0067] | 0.767 [0.605, 0.873] | 0.894 [0.797, 0.952] |
| `drop_h4_argon` (`= drop_family_argon`) | `h4_argon` | 0.0693 [0.0538, 0.0869] | 1.007 [0.816, 1.218] | 0.353 [0.313, 0.397] | -0.0493 [-0.0714, -0.0287] | +0.0009 [-0.0015, +0.0032] | 0.757 [0.583, 0.874] | 0.899 [0.810, 0.955] |
| `drop_opus` | `opus` (H2) | 0.0691 [0.0531, 0.0878] | 1.016 [0.813, 1.249] | 0.345 [0.302, 0.389] | -0.0496 [-0.0721, -0.0280] | +0.0006 [-0.0004, +0.0017] | 0.779 [0.621, 0.886] | 0.897 [0.799, 0.957] |
| `drop_h4_opus` | `h4_opus` | 0.0689 [0.0534, 0.0864] | 1.028 [0.826, 1.255] | 0.352 [0.310, 0.395] | -0.0498 [-0.0720, -0.0289] | +0.0004 [-0.0008, +0.0016] | 0.768 [0.603, 0.877] | 0.902 [0.814, 0.957] |
| `drop_edit_similarity` | `edit_similarity` | 0.0688 [0.0531, 0.0868] | 1.021 [0.818, 1.252] | 0.350 [0.309, 0.394] | -0.0499 [-0.0725, -0.0286] | +0.0003 [-0.0008, +0.0015] | 0.770 [0.605, 0.879] | 0.899 [0.805, 0.957] |
| `drop_ident_jaccard` | `ident_jaccard` | 0.0685 [0.0528, 0.0867] | 1.003 [0.803, 1.232] | 0.344 [0.302, 0.388] | -0.0502 [-0.0725, -0.0292] | +0.0001 [-0.0005, +0.0006] | 0.778 [0.617, 0.883] | 0.898 [0.801, 0.957] |
| `drop_h4_astra` | `h4_astra` | 0.0682 [0.0525, 0.0866] | 1.006 [0.804, 1.239] | 0.344 [0.303, 0.387] | -0.0504 [-0.0729, -0.0292] | -0.0002 [-0.0013, +0.0008] | 0.780 [0.617, 0.888] | 0.899 [0.800, 0.960] |
| `drop_excess_thm_log` | `excess_thm_log` | 0.0678 [0.0524, 0.0856] | 1.010 [0.811, 1.238] | 0.344 [0.304, 0.387] | -0.0509 [-0.0735, -0.0295] | -0.0007 [-0.0022, +0.0007] | 0.791 [0.637, 0.890] | 0.902 [0.809, 0.959] |
| `drop_family_astra` | `astra, h4_astra` | 0.0686 [0.0545, 0.0836] | 1.040 [0.848, 1.244] | 0.360 [0.319, 0.402] | -0.0500 [-0.0717, -0.0299] | +0.0002 [-0.0054, +0.0043] | 0.774 [0.615, 0.876] | 0.910 [0.837, 0.955] |
| `drop_family_opus` | `opus, h4_opus` | 0.0689 [0.0530, 0.0870] | 1.021 [0.818, 1.249] | 0.347 [0.305, 0.391] | -0.0498 [-0.0722, -0.0284] | +0.0004 [-0.0007, +0.0015] | 0.776 [0.617, 0.883] | 0.900 [0.807, 0.958] |
| `drop_all_4_structural` (`judges_only_5`) | all `4` structural | 0.0758 [0.0582, 0.0966] | 1.071 [0.854, 1.325] | 0.373 [0.330, 0.419] | -0.0429 [-0.0679, -0.0184] | +0.0073 [-0.0014, +0.0173] | 0.808 [0.682, 0.885] | 0.863 [0.741, 0.937] |
| `drop_all_5_judges` (`structural_only_4`) | all `5` LLM judges | **0.1035** [0.0795, 0.1295] | **1.251** [1.022, 1.490] | **0.458** [0.408, 0.510] | **-0.0152 [-0.0378, +0.0058]** | **+0.0351 [+0.0114, +0.0600]** | 0.627 [0.445, 0.747] | 0.735 [0.628, 0.827] |

## 3. Cohort-specific highlights (`old` `75` items vs `new` `100` items; full rows in CSV)

| Condition | Old `RPS` (`dRPS` vs Full `[95% CI]`) | New `RPS` (`dRPS` vs Full `[95% CI]`) | Interpretation |
| --- | --- | --- | --- |
| `full_candidate_fsc_v1` | 0.1031 (reference) | 0.0424 (reference) | Baseline (`old` bias `+0.186`, `new` bias `-0.100`) |
| `drop_thm_ratio` | 0.1134 (**`+0.0104 [+0.0009, +0.0202]`**) | 0.0425 (`+0.0001 [-0.0042, +0.0041]`) | `thm_ratio` helps on `old` incomplete outputs; near-constant (`90%` at `1.0`) on `new` |
| `drop_all_4_structural` (`judges_only_5`) | 0.1210 (**`+0.0179 [+0.0026, +0.0364]`**) | 0.0418 (`-0.0006 [-0.0099, +0.0077]`) | Structural counts help anchor `old` bias (`+0.186` vs `+0.366`), add `0` on `new` |
| `drop_all_5_judges` (`structural_only_4`) | 0.1463 (`+0.0432 [-0.0054, +0.0950]`) | 0.0714 (**`+0.0289 [+0.0121, +0.0486]`**) | Structural features alone tie the constant on `new` (`0.0714` vs `0.0708`, `r_s = 0.037`) |

## 4. Denominators, completeness, optimizer convergence, and caveats

- **Denominators & convergence:** `175/175` artifacts (`50/50` tasks, `445/445` ratings). Across all `14` unique refit specifications $\times 5$ folds = **`70/70` fold refits**, `optimizer_success = True` on **`70/70` (`0` unconverged folds; max weight norm across all `70` fits = `6.24`)**. `0` failed or skipped table entries.
- **Caveats:**
  1. **Diagnostic, not confirmation:** Refits reuse the fold hyperparameters chosen on `DEV_HISTORY_445` in Experiment 29 without re-running inner hyperparameter selection; `no DT`; not Lean-checked proofs.
  2. **Collinearity / redundancy among frontier judges:** Small single-input `dRPS` changes (`<= 0.0030` across individual LLM columns) reflect inter-family correlation (`r ~ 0.80–0.88`), **not** irrelevance of LLM judges—removing all `5` LLM columns degrades `RPS` by `+0.0351`.

## Appendix: Provenance and Source File for Every Number

- **Execution harness & model:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`), orchestrated by `Gemini 4 Carbon (High)` in `Antigravity CLI`, `$0.00` spend, `0` model calls, `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, and `XAI_API_KEY` unset.

| Number(s) in Report | Exact Source File & Field / Row |
| --- | --- |
| All `16` model rows $\times 3$ strata (`pooled`, `old`, `new`) `RPS`, `CE`, `TVD`, `dRPS`, `Spearman`, `Pearson` (Sections 1–3) | `results/exp42_ablation_summary_12-02-2026.csv` rows `2–52` & `results/exp42_ablation_12-02-2026.json` `evaluation` |
| `70/70` fold convergence flags, weight norms, and `SciPy 1.17.1` vs `1.18.1` diff (`6.09e-06` `RPS`, `0.00233` max cell) | `results/exp42_ablation_12-02-2026.json` `completeness_gate` & `fold_diagnostics` |
| New-cohort `90.0%` `thm_ratio == 1.0` reference | `experiments/26_how_new_and_old_human_ratings_fix_06_08_08_and_expand_5metric_eval_start_24Nov2026/results.md` line `14` |

## Light QA note (12-03-2026)

Light QA (12-03-2026, ub9sc, Claude Sonnet 5.5 in a headless Claude Code run, CPU reads only, no model call on the data, analysis code not re-run): re-read this whole results.md (not only the job log) and checked that the bottom line, the hypothesis table and the body tables agree; re-did the arithmetic that can be redone from the printed numbers (differences of rounded RPS values, ratios, percentage shares); confirmed every linked file in this folder exists; scanned the folder for API keys, private keys and e-mail addresses (none found). Not done: re-deriving numbers from the CSV/JSON receipts, re-running scripts or tests, independent re-review by another model (the full mega QA is a separate task).

**This experiment:** Verdict PASS stands. Spot checks of Section 2 against the printed RPS values: drop_thm_ratio 0.0729 - 0.1186 = -0.0457; drop_astra 0.0715 - 0.1186 = -0.0471 (printed -0.0472); structural_only_4 0.1035 - 0.0684 = +0.0351; judges_only_5 0.0758 - 0.1186 = -0.0428 (printed -0.0429). All nine single-input and three family drops are listed and agree with the bottom line (0.0678 to 0.0729 range). Structural features alone do not beat the constant on pooled or new data.
