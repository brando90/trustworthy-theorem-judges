# Pre-registration: Feasibility audit of Lean-checked outcomes as a second validation target for VeriBench judges (12-02-2026)

**Doc link:** `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/PREREG.md`

**Dated:** 12-02-2026, written before any test or script for Experiment 44 was created or executed.
**Owner:** Brando Miranda. **Orchestrated by:** `Gemini 4 Carbon (High)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker). **Execution harness:** CPU-only (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`).
**Status & scope:** **Diagnostic feasibility audit, not confirmation.** Audits local repository manifests, Lean source files, kernel/static flags, cross-corpus overlaps (`100` rated Experiment 09 artifacts, `75` rated Experiment 01 artifacts, `256` `VB256` tasks, `256` `TinyVeriBench-256` tasks, `41` Slim `EasySet` tasks), and `DEV_HISTORY_445` (`no DT`, static flags vs Lean-checked status distinguished explicitly).

## 1. Question

Across `trustworthy-theorem-judges` and the local VeriBench checkouts/snapshots it points to on `skampere1`:
1. Exactly which tasks have a formal Lean 4 gold specification (and which of those gold specs are already Lean-kernel-checked vs drifted/placeholder/`native_decide`-dependent)?
2. Exactly which candidate Lean artifacts already have a **Lean-checked** pass/fail or kernel-axiom flag vs only **static/syntactic** `sorry`/`admit`/`axiom`/`native_decide`/vacuity/shadowing flags, and what is the exact task-ID and artifact-SHA-256 overlap with the **`100` rated Experiment 09 outputs** (`25` tasks $\times$ `4` native frontier solvers)?
3. Can static admission/syntax flags (`sorry`, `axiom`, `native_decide`, format, vacuity, shadowing) on the `100` rated artifacts explain human `0..5` ratings (`Target A`), or are they near-saturated ceiling checks that fail the set-aware constant bar?
4. What **exact data pull and local Lean build** does a follow-on experiment need on `skampere1`, and what is the **ranked `[p N/10]` follow-on experiment design** respecting Experiment 33's strict `Target A` / `Target B` / `Target C` separation?

## 2. Hypotheses (fixed before running the Experiment 44 audit script)

- **H1 (gold spec completeness vs missing per-artifact Target B certificates on the `100` rated outputs):**
  1. `25/25` (`100%`) of Experiment 09's rated tasks have formal Lean `4.22.0` gold specifications (`reference.lean`) locally verified in `ACCEPTANCE_10-12-2026.md` (`0` `sorry`/`admit`, standard axioms `{propext, Classical.choice, Quot.sound}`, differential-checked against Python), whereas among the `25` historical Experiment 01 tasks (`provenance.json`), `>= 5` had placeholder/drifted gold statements at annotation time (`reference_placeholder_at_annotation == True` or `reference_annotation_vs_snapshot.status == "statements_changed"`).
  2. **`0/100`** rated Experiment 09 candidate Lean files currently have committed Lean-checked `Target B` directional entailment certificates (`candidate_spec => gold_obligation`) or committed `gate.py --kernel-audit` CSV rows on `skampere1` (and `/lfs/skampere1/0/brando9/veribench` is at `04c9d7143f`, missing `Exp 171` `389c296d57` and `Exp 175` `f2c6e4cecd`).
- **H2 (task-ID overlap exists with `VB256`/`TinyVeriBench-256`, while byte-exact candidate overlap is `0/100`):**
  1. At least **`>= 5` of the `25`** Experiment 09 tasks overlap by canonical VeriBench `task_id` with `VB256` (`256` tasks in `vb256_all_splits.json`), enabling direct task-matched cross-referencing once `Exp 175` (`1,024` runs) is pulled.
  2. **`0/100`** rated Experiment 09 candidate `SHA-256` hashes overlap with `TinyVeriBench-256`'s `256` Lean-checked `historical_natural_agent` files (`gate_tiny256.csv`), because Experiment 09's `100` candidates come from `11-11`..`11-17-2026` native `Claude Code`/`Grok CLI`/`Antigravity CLI` runs (`75` files) and `Exp 85` `Codex` (`25` files).
- **H3 (static `sorry`/`axiom`/gate flags are near-saturated on the `100` rated outputs and fail the set-aware constant on `RPS`):**
  1. On the `100` rated Experiment 09 candidate Lean files (`25` tasks, `250` human ratings), **`>= 90/100`** candidates have `0` syntactic `sorry`/`admit` tokens and `0` `axiom` declarations in comment-stripped Lean source.
  2. Mapping all `6` static Experiment 23 gate indicators (`uses_sorry_or_admit`, `declares_axiom`, `native_decide_in_theorem`, `has_pre_post_correctness`, `vacuous_prop_flag`, `shadow_flag`) to `6`-class human-rating forecasts via `5`-fold task CV (`cv5_fold`, `lib29.Ordinal`, `10,000` task-cluster bootstrap draws, `seed = 20261127`) **fails** to beat `foldwise_set_aware_constant` on `RPS` (`95%` CI of `dRPS` includes `0`) on the `100` new artifacts, whereas cached `candidate-fsc-v1` and `FG8_3fam_struct` **beat** both `foldwise_set_aware_constant` and the static gate-flag forecast (`paired dRPS` `95%` CI `< 0`, `dCE <= 0`, `dTVD <= 0`).

## 3. Primary Metrics, Data & SHA-256 Pins

1. **Primary metrics:**
   - Exact verified denominator counts (`tasks_with_gold_spec`, `gold_lean_checked`, `artifacts_lean_kernel_checked_committed`, `artifacts_static_sorry_free`, `task_overlap_with_exp09_25`, `sha256_overlap_with_exp09_100`) across all `6` local corpora (`Exp09_New100`, `Exp01_Old75`, `Exp23_TinyVB256`, `Exp23_VB256`, `Exp31_Slim41`, `Local_VeriBench_Checkout`).
   - Proper distributional forecasting metrics (**`RPS`**, **`CE`**, **`TVD`** first with `10,000`-draw task-cluster bootstrap `95%` CIs, `seed = 20261127`; **`Spearman`** and **`Pearson`** secondary at the end) on the `100` rated Experiment 09 artifacts (`25` tasks, `250` ratings) and `175` pooled `DEV_HISTORY_445` artifacts (`50` tasks, `445` ratings) comparing `static_gate6_ordinal` vs `foldwise_set_aware_constant`, `candidate-fsc-v1`, and `FG8_3fam_struct`.
2. **SHA-256 pins (`12` local files verified before execution):**
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
   - `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/structural_features_11-26-2026.csv`: `d5592f66cdd5a304b83d216846a2400262b6e7aecdbec1c5ab05c0c0b25d530b`
   - `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results/input_hash_audit_11-26-2026.json`: `74acc081dbf5301f204e2bfec6bae2623b8ed8cc07cc6bff35c7d65c7b5edf24`
   - `experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings/Brando_Miranda__native_main_A1.csv`: `173e956e6702b32491188e29d5ab7c30c6c6d011aa325a3b6e70ccac64308be8`
   - `research_artifacts/09_human_rating_collection/preparation_11-09-2026/full_team_11-14-2026/COHORT_100_NATIVE_COMMITMENT.json`: `f06f7bdf9e23eac4b05cecad88e96b969c54da7561e0169bb684fc650369a398`
   - `research_artifacts/09_human_rating_collection/preparation_11-09-2026/native_harness_packet_11-11-2026/inputs_and_existing/INPUT_MANIFEST.json`: `e7a46a58a90cc23491f3db033d7dc749616f160da0b868962a3b5d8ec1b61e29`
   - `research_artifacts/09_human_rating_collection/upstream_source/experiments/114_fix_rylans_detected_bugs_human_rating_packet/ACCEPTANCE_10-12-2026.md`: `48ddb2236987cc6acbaa123cc9c2a1f7534679f22abdfec9ccd766857c7f34b2`
   - `experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v2_vb256/inputs/vb256_all_splits.json`: `b2e32dddc306088610152a186fee88c88828f85f2a4ad97215ee64dce80eda21`
   - `experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v1_tinyveribench256/inputs/tiny256_manifest.json`: `99a46224c10b6c113506b60736960278ccde4de64d522b9ce139ea895adb7d71`
   - `experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v1_tinyveribench256/results/gate_tiny256.csv`: `437c2e7652a0e91fc966cd954856665ca11e3ba10d44f2d1fbf83603f81c0e56`
   - `experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PROVER_TRIANGULATION_AND_GATES.json`: `2fd23dead45160bd35ca36fc6a85e1717a66a5df49f259029a8389b71c49674e`
   - `/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test/inputs/provenance.json`: `878d32a28b55b17dc571ed876f70abc8523dd688c11528c60b24bf81c937c484`

## 4. Exact Pass/Fail Rule, Falsifier, Completeness Gate, Hardware, and Cost

- **What counts as "beats":** Paired `dRPS` `95%` task-cluster bootstrap CI strictly `< 0` AND point `dCE <= 0`, `dTVD <= 0`.
- **Falsifier:**
  - If committed Lean-checked `Target B` directional entailment certificates already exist locally on `skampere1` for the `100` rated Experiment 09 artifacts, `H1` is **falsified** (no external pull needed — score them immediately).
  - If static `sorry`/`axiom`/gate flags (`static_gate6_ordinal`) beat `foldwise_set_aware_constant` on the `100` rated Experiment 09 artifacts (`dRPS` `95%` CI `< 0`), `H3` is **falsified** (static admission checks alone already carry distributional human-rating signal on native frontier outputs).
- **Exact verdict rule:**
  - **`FEASIBLE WITH TARGETED DATA PULL & LOCAL MATHLIB CACHE — STATIC FLAGS NEAR-SATURATED (diagnostic)`** if `H1`, `H2`, and `H3` all hold.
  - **`STATIC GATE FLAGS ALREADY PREDICTIVE OR TARGET B ALREADY LOCAL (diagnostic)`** if any clause of `H1`, `H2`, or `H3` fails; state plainly which hypothesis failed.
- **Completeness & privacy gates:** Audit `100/100` Experiment 09 artifacts (`25/25` tasks), `75/75` Experiment 01 artifacts (`25/25` tasks), `256/256` `VB256` tasks, and `256/256` `TinyVeriBench-256` tasks (`0` skipped entries; `sealed/` never touched; zero rater names, emails, `(rater_id, item_id)` rows, or old solver source code in outputs).
- **Hardware & cost:** CPU-only (`no model, python on skampere1`), `$0.00` spend, **`0` model calls** (and zero modifications to `rating_task_packet/`).
