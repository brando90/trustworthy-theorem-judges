# Pre-registration: Lock Wave-2 disjoint T/A/H roster plan and single-vector production-candidate SHA-256 (12-01-2026)

**Doc link:** `experiments/39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/PREREG.md`

**Dated:** 12-01-2026, written before generating the Wave-2 roster specification or single-vector production-candidate freeze package.
**Owner:** Brando Miranda. **Prepared by:** `ub9sc` (`ultimate brando9 scalable coworker`); cold-runnable helper prompt in `plan/helpers/h5a.md`.
**Status & scope:** **Pre-registered governance & CPU-freeze task (N5 Part A only; N5 Part B human rater recruitment/dispatch is strictly out of scope before 12-11-2026 and Brando's Experiment 15 sign-off).**

## 1. Question and Governance Purpose

`PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` §4 (`experiments/02_.../`) and `Experiment 34 results.md` (lines 16–17, 126) state that Wave-2 cannot open until two pre-dispatch artifacts exist and pass deterministic checks:
1. **Dated Wave-2 follow-on roster specification (`WAVE2_DISJOINT_ROSTER_PLAN_12-01-2026.md` + `.json`):** Naming the power-justified sealed-test size `m = |T_test|` (from Experiment 34's `wave2_power_11-29-2026.json`), the grouped task-family exclusion & candidate pool from `veribench@1.3` (`T_train`, `T_val`, `T_test`), the disjoint solver-configuration generation pins (`A_train`, `A_val`, `A_test`), and the disjoint Wave-2 rater slot IDs (`H_train`, `H_val`, `H_test` using unassigned prospective slot codes `W2_H01..W2_H18`—never inventing human names or contacting raters), with a machine-checked proof of zero overlap among all `9` sets, `DEV_HISTORY_445`, and the `35` excluded historical/Exp-09 roster IDs.
2. **Single-vector production-candidate SHA-256 package (`production_candidate_pre_wave2/`):** In Experiment 29, `candidate-fsc-v1` (`CANDIDATE.json` SHA-256 `469777e5e6f2b439dd2701e457886f14c54dc1606e5feb22a61af53a7157389d`) stored **five out-of-fold parameter vectors**, not a single deployed vector for unseen Wave-2 tasks. Using **only** `DEV_HISTORY_445` (`175` items, `50` tasks, `445` ratings; zero Wave-2 data), fit and SHA-256-pin the single full-`DEV_HISTORY_445` parameter vector for (a) the modal `candidate-fsc-v1` cumulative-logit specification (`astra`, `opus`, `h4_astra`, `h4_argon`, `h4_opus`, `thm_ratio`, `excess_thm_log`, `ident_jaccard`, `edit_similarity`; `CE`, $\alpha=0$, $m=0.25$, $T=1.0$) and (b) the pure all-frontier `H2`-free/`H3`-free `FG8_3fam_struct` `(M+K)` specification (`CE`, $\alpha=0.3$, $\eta=0.0$, `use_quad=True`), while explicitly recording Experiment 33 Phase 1 model-hygiene gates (`item091..item100` `Opus` harness unification and `agy_argon` `label_in_prompt >= 0.99`) that must complete before unsealing Wave-2.

## 2. Hypotheses / Verification Gates (deterministic + CPU diagnostic)

- **G1 (9-set T/A/H disjointness & exclusion proof):** Automated validator confirms `0` pairwise intersections across `(T_train, T_val, T_test)`, `(A_train, A_val, A_test)`, `(H_train, H_val, H_test)`, `0` overlap (exact ID and grouped stem family per Amendment §1.1) with the `50` `DEV_HISTORY_445` tasks and `175` artifacts, and `0` overlap with all `35` excluded roster IDs (`A1`, `T01`–`T30`, `V01`, `V02`, `V04`, and May-2026 `T10`, `T19`, `T23`).
- **G2 (reproducible single-vector production fit & probability validity):** Both full-`DEV_HISTORY_445` single-vector fits (`candidate_fsc_v1_full50_modal` and `fg8_3fam_struct_full50`) converge (`optimizer_success = True`), output valid 6-category distributions (`q_k >= 1e-6`, `|sum(q) - 1| <= 1e-12`), reproduce bit-identically (`max_abs_diff == 0.0`) on a fresh refit, and record their reference `DEV_HISTORY_445` OOF `RPS`, `CE`, `TVD` (`10,000` task-cluster bootstrap draws, `seed = 20261127`, labeled **diagnostic, not confirmation**).
- **G3 (Wave-2 power consistency):** Chosen default Wave-2 test size (`m = 51` task families for `80%` two-sided power at `0.0351` effect, alongside documented floor `m = 23` and Experiment 15 `13 / 49 / 234` and `37 [3–155]` options) matches `experiments/34_.../results/wave2_power_11-29-2026.json` exactly.

## 3. Data & SHA-256 Pins

- `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md`: `14,452` bytes (verified SHA-256 in script)
- `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
- `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/CANDIDATE.json`: `469777e5e6f2b439dd2701e457886f14c54dc1606e5feb22a61af53a7157389d`
- `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv`: `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8`
- `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv`: `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98`

## 4. Exact Pass/Fail Rule, Completeness Gate, Hardware, and Cost

- **Pass/Fail rule:** **`PASS (pre-Wave-2 governance & freeze ready; awaiting Phase 1 hygiene + Brando Exp 15 sign-off)`** if and only if `G1`, `G2`, and `G3` all pass with `0` disjointness violations, `0` privacy leaks, and `175/175` (`50`-task) completeness on the diagnostic reference table (`RPS`, `CE`, `TVD` first; `Spearman`, `Pearson` secondary). Otherwise **`FAIL`**.
- **Out of scope:** Contacting raters, creating Google Sheets, dispatching packets, or touching any `sealed/` directory (N5 Part B).
- **Hardware & cost:** CPU-only Python (`$0.00` spend, `0` model calls).
