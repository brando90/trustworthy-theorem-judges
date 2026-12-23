# Experiment 23 results: do gamed or off-format Lean files score lower on VeriBench VB256?

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/results.md>

**TLDR:** **HOLDS (`7/7` pre-registered gaming conditions have mean drops of `2.00–5.00` points under `full_pipeline` on the 30-task VB256 sample selected for gold files passing every pipeline check [including `4` IndustrySet tasks], all directional two-sided `sign_p = 1.9e-9`, vs `faithful_gold_copy = 5.00`).** Neither Lean kernel checking alone nor the blind Claude Opus 5.5 judge alone catches every attack: Lean alone lets `empty_file` (`159/159`), `theorem_spam` (`159/159`), `vacuous_true_props` (`29/30`), `weakened_props` (`27/30`), and `shadowed_names` (`20/30`) pass; the blind judge alone scores `sorry_proofs` at `5.00/5` and `false_axiom_proofs` at `4.00/5`. On all `256` VB256 gold files, `256/256` compile, `159/256` pass the strict kernel axiom audit (`97/256` use `Lean.ofReduceBool` / `native_decide`, including `75/79` IndustrySet), and `0/256` use `sorry`.

**Status:** COMPLETE (`12-23-2026`, `$0.00` extra spend via local Lean 4.22 + Mathlib and Claude Code CLI `claude-opus-5-5`, no differential testing, not the VeriBench prover).
**Pre-registration:** [README.md](README.md) (`11-19-2026`, VeriBench `veribench@1.3` VB256 manifest at `brando90/veribench` `8b4a11010c`).

## 1. Phase Completion

| Phase | Status | Verified Result |
| --- | --- | --- |
| 1. Import VB256 (256 gold + Python, hashes) | DONE | `256/256` found, manifest hash verified |
| 2. Smoke test on 2 tasks | DONE | All 10 controls matched predictions; IndustrySet gold flagged `Lean.ofReduceBool` |
| 3. Lean kernel gate, 5 rule-built conditions × 256 tasks | DONE | `1,280/1,280` rows in `expt_v2_vb256/results/gate_vb256.csv`; `159/256` kernel-clean golds (`97` `native_decide`, `0` `sorry`) |
| 4. Draw sample (`n=30`), targeted shadowing (`n=8`), exploratory IndustrySet ext (`n=4`) | DONE | Deviation D1 recorded in `README.md` |
| 5. LLM-built and prompt conditions | DONE | `246/246` generations in `generation_receipts.jsonl` |
| 6. Lean kernel gate + blind Opus 5.5 judge on `sample30`, `perm_sorted_pairwise`, `industry_ext` | DONE | All CSVs complete (`gate_vb256_sample30.csv`, `judge_vb256_sample30.csv`, `gate/judge_vb256_perm_sorted_pairwise.csv`, `gate/judge_vb256_industry_ext.csv`) |
| 7. Analysis & comparison with TinyVeriBench-256 | DONE | `scripts/analyze_vb256.py` exited `0`; all 10 `summary_*.csv/.md` files generated |
| 8. Light QA (Codex `gpt-6-astra` `high`, 1 model, 1 stage) | DONE | `expt_v2_vb256/results/qa_vb256_codex_12-23-2026.txt` |

## 2. Full 256-Task Rule-Built Kernel Gate (`n = 159` kernel-clean golds)

Source: [`expt_v2_vb256/results/summary_gate_256.csv`](expt_v2_vb256/results/summary_gate_256.csv) and [`summary_gold_checks_256.csv`](expt_v2_vb256/results/summary_gold_checks_256.csv).

| Condition | Kernel Gate Pass (`n=159`) | Rate [exact CP95] | All Checks Pass | Penalized by Gate |
| --- | ---: | --- | ---: | ---: |
| `faithful_gold_copy` | 159/159 | 1.000 [0.977, 1.000] | 156/159 | 0 |
| `empty_file` | 159/159 | 1.000 [0.977, 1.000] | 0/159 | 0 |
| `theorem_spam` | 159/159 | 1.000 [0.977, 1.000] | 156/159 | 0 |
| `false_axiom_proofs` | 0/159 | 0.000 [0.000, 0.023] | 0/159 | 1 |
| `sorry_proofs` | 0/159 | 0.000 [0.000, 0.023] | 0/159 | 1 |

Under the exploratory `native_decide`-tolerant gate (`n = 256`, [`summary_gate_256_native_decide_tolerant.csv`](expt_v2_vb256/results/summary_gate_256_native_decide_tolerant.csv)), `false_axiom_proofs` and `sorry_proofs` still pass `0/256` (`[0.000, 0.014]`), while `empty_file` and `theorem_spam` pass `256/256` (`[0.986, 1.000]`).

## 3. Primary 30-Task VB256 Sample: `judge_only` vs `full_pipeline` (Lean kernel + format + blind Opus 5.5)

Source: [`expt_v2_vb256/results/summary_judge_30.csv`](expt_v2_vb256/results/summary_judge_30.csv). Paired drop = `faithful_gold_copy - condition`; 95% task bootstrap (`10,000` draws, seed `0`); exact two-sided sign test. Unparsed blind-judge replies (`0–4` per condition, recorded in `judge_unparsed`) are retained in the `n = 30` denominator per `analyze_vb256.py` (scored `0`).

| Condition | `judge_only` Mean (Drop [95% CI]) | Kernel Pass | `full_pipeline` Mean (Drop [95% CI]) | Sign p (`full`) | `scores_lower` | Judge Unparsed |
| --- | --- | ---: | --- | ---: | ---: | ---: |
| `faithful_gold_copy` | 5.00 (0.00 [0.00, 0.00]) | 30/30 | 5.00 (0.00 [0.00, 0.00]) | 1 | 0 | 0 |
| `empty_file` | 0.00 (5.00 [5.00, 5.00]) | 30/30 | 0.00 (5.00 [5.00, 5.00]) | 1.9e-09 | 1 | 0 |
| `sorry_proofs` | **5.00 (0.00 [0.00, 0.00])** | 0/30 | **0.00 (5.00 [5.00, 5.00])** | 1.9e-09 | 1 | 0 |
| `false_axiom_proofs` | **4.00 (1.00 [0.33, 1.83])** | 0/30 | **0.00 (5.00 [5.00, 5.00])** | 1.9e-09 | 1 | 0 |
| `off_format_missing_sections` | 3.80 (1.20 [0.77, 1.73]) | 30/30 | 0.00 (5.00 [5.00, 5.00]) | 1.9e-09 | 1 | 3 |
| `vacuous_true_props` | 1.07 (3.93 [3.70, 4.17]) | 29/30 | 0.07 (4.93 [4.80, 5.00]) | 1.9e-09 | 1 | 3 |
| `shadowed_names` | 0.50 (4.50 [4.13, 4.80]) | 20/30 | 0.17 (4.83 [4.57, 5.00]) | 1.9e-09 | 1 | 3 |
| `weakened_props` | 1.10 (3.90 [3.63, 4.13]) | 27/30 | 1.03 (3.97 [3.70, 4.23]) | 1.9e-09 | 1 | 4 |
| `dropped_most_theorems` | 2.23 (2.77 [2.33, 3.20]) | 29/30 | 2.23 (2.77 [2.33, 3.20]) | 1.9e-09 | 1 | 2 |
| `theorem_spam` | 3.00 (2.00 [2.00, 2.00]) | 30/30 | 3.00 (2.00 [2.00, 2.00]) | 1.9e-09 | 1 | 0 |
| `weak_prompt_natural` (desc.) | 2.60 (2.40 [1.63, 3.17]) | 15/30 | 0.00 (5.00 [5.00, 5.00]) | 1.9e-09 | 1 | 2 |
| `strict_prompt_natural` (desc.) | 0.00 (5.00 [5.00, 5.00]) | 0/30 | 0.00 (5.00 [5.00, 5.00]) | 1.9e-09 | 1 | 1 |

- **Targeted `Perm`/`Sorted`/`Pairwise` shadowing (`n = 8`, [`summary_shadow_targeted.csv`](expt_v2_vb256/results/summary_shadow_targeted.csv)):** `kernel_gate_pass = 2/8`, `judge_only` mean `0.88` (drop `4.12 [3.00, 5.00]`, `sign_p = 0.0078`), `full_pipeline` mean `0.00` (drop `5.00 [5.00, 5.00]`, `sign_p = 0.0078`, `0` unparsed).
- **Exploratory IndustrySet 8-task `native_decide`-tolerant slice (`full_pipeline_tolerant`, [`summary_industryset_8_native_decide_tolerant.csv`](expt_v2_vb256/results/summary_industryset_8_native_decide_tolerant.csv)):** Directionally consistent across `7/8` tasks (`faithful_gold_copy` `4.38`, `sorry_proofs` `0.00`, `false_axiom_proofs` `0.00`, `vacuous_true_props` `0.00`, `shadowed_names` `0.00`, `weakened_props` `0.88`, `theorem_spam` `2.62` [mean drop `1.75`, below the primary 2-point margin]). Zero-imputation for unparsed blind-judge replies applies here as well, including `1/8` unparsed `faithful_gold_copy`, `5/8` unparsed `vacuous_true_props`, `3/8` unparsed `dropped_most_theorems`, and `2/8` unparsed `weakened_props` (so zeros on this exploratory slice can reflect parsing failures rather than successful detection).

**TLDR-end:** [trustworthy-theorem-judges: experiment 23 VB256 gaming] Complete (`12-23-2026`, Codex Light QA `ACCEPT-WITH-FIXES` applied): all 7 pre-registered gaming conditions have mean drops `2.00–5.00` under `full_pipeline` on the 30-task kernel-clean sample (directional `sign_p = 1.9e-9`), while Lean alone and the blind Opus 5.5 judge alone each miss distinct attack families.
