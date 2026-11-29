# Plan: six complementary trust pillars for frontier formal specification coverage judges

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md>

**TLDR:** Establish trust in a frontier LLM formal specification coverage (FSC) judge by combining six falsifiable pillars: (1) Lean 4 directional prover triangulation and conditional proof-assisted hybrid ablation, (2) consolidated and single-shot sealed proper human evaluation under a formal prospective split amendment, (3) axiomatic and gaming stress-tests calibrated to the `0–5` human rubric, (4) reference-anchoring invariance, (5) cross-family two-one-sided-test (TOST) neutrality and selective abstention, and (6) end-to-end VB256 leaderboard validity.

**Date:** 11-29-2026
**Status:** PLAN / PRE-REGISTRATION ONLY — 0 new model, prover, or Lean calls executed; all thresholds `(planned — unmeasured)`.

## Core design principle

A judge is **not** declared trustworthy because it correlates with a prover or with humans on one metric. Under this plan, a frontier FSC judge earns deployment trust only if it passes **two orthogonal requirements simultaneously**:
1. **Distributional calibration to humans (Target A):** calibrated six-class forecasts (`0–5`) that beat **both** the cohort/tier-aware constant and the prior frozen baseline on normalized ranked probability score (**RPS**, `95% CI < 0`), do not worsen cross-entropy (**CE**) or total variation distance (**TVD**) against the tier-aware constant (`point ΔCE <= 0`, `point ΔTVD <= 0`), and keep `|bias| <= 0.15` and `ICC(A,1) >= 0.85` on a fresh sealed split using **`10,000` task-cluster bootstrap draws**.
2. **Formal & behavioral soundness (Targets B/C and stress-tests):** low confident full-coverage false-pass rate against kernel-checked Lean 4 countermodels (requiring `>= 60` independent task-disjoint countermodels for statistical `<= 5%` upper-bound certification), rubric-consistent penalty on adversarial gaming, reference-form invariance, cross-family equivalence within `[-0.20, +0.20]`, and selective abstention improvement.

All new judge and prover runs must use **frontier models** per `AGENTS.md` (no older Claude generations or small open-weight models unless Brando explicitly authorizes an ablation), and **no paid application programming interface (API) spend** occurs without explicit user authorization. Uncertainty everywhere uses **`10,000` task-cluster bootstrap draws** unless stated otherwise.

---

## Pillar 1 — Kernel-checked directional prover triangulation & proof-assisted hybrid judge

### 1.0 Five structural fixes over Slim Barkallah’s 2025 design

| Bug in Slim Barkallah (2025) | Impact in `autumn_Research_2025-2.pdf` & Exp 31 | Fix in Experiment 33 |
| --- | --- | --- |
| **1. Symmetric equivalence (`A ↔ B`)** | Penalizes stronger/richer candidate specifications that validly imply gold (`candidate ⇒ gold`) without `gold ⇒ candidate`. | **Directional FSC:** primary Target B checks `candidate_spec ⇒ gold_obligation`; symmetric `↔` is retained **only** in Sub-study 1A (replication) and Pillar 4 equivalent-gold swap verification. |
| **2. Direct Mathlib reproving (Figure 8)** | Lean proved `associativity_thm_1 ↔ addNat_comm_2` directly via `Nat.add_assoc`/`Nat.add_comm`, leaving candidate assumption `h` unused. | **Explicit hypothesis + candidate-free anti-trivial check:** require `candidate` as an explicit local hypothesis AND verify the bridge proof fails when `candidate` hypotheses are dropped (adapted from VeriBench `Exp 175` `BridgeGenLib`/`WitLib` + `Exp 31` §3.3). |
| **3. Conflated denominators** | Prose defined gold-theorem match fraction while archived CSV divided by `candidate × reference` theorem pairs. | Report **both** denominators explicitly: primary per-gold-obligation coverage (`proved_gold_thms / total_gold_thms`) and secondary all-pair density (matching Exp 31 replay). |
| **4. Filtering to `compile_and_positive` (`11/41`)** | Turning timeouts/compile errors into `0` or conditioning correlation on positive files (`11/41`) hid the `-0.251`/`-0.022` all-file result. | **Three-valued prover accounting** over `100%` of scheduled items (`Proved`, `Refuted by Lean countermodel`, `Unresolved / Timeout / Compile Error`); timeouts remain `Unresolved`, never negative truth labels. |
| **5. Correlation-only comparison** | Figure 7 (`rho = 0.707`, `tau = 0.595`; OCR `0.566`) on `11` files cannot detect leniency bias, high-confidence false passes, or proper probabilistic calibration. | Evaluate confident `score = 5` false-pass rates (`Target A` vs `Target B` countermodels), rubric-calibrated diagnostics, and binary Brier loss once authorized natural `Target C` runs exist. |

### 1.1 Sub-study 1A — Replicate Slim’s 41-file study with frontier judges (holding prover fixed)

- **Scope:** All `41` historical EasySet files from `brando90/veribench` revision `3f62146ef7dbbec57afcee8307fe7a51b6ce2e36` ([Exp 31](../31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/README.md)), **holding Slim’s archived `DeepSeek-Prover-V2-7B` pass@8 and Aesop scores fixed** so stronger judges are not confounded with a stronger prover.
- **Provenance status (`009a492` / `0235691`):** [Exp 31 results](../31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/results.md) already recovered the exact archived plotting-script CSV series (`Spearman 0.707 / Pearson 0.694` on the `11` compile-pass positive files and `0.269 / 0.325` across all `41`; distinct from the 10-run sensitivity tables), while visual identity with Figure 7 (where PNG shows `tau = 0.595` vs. OCR `0.566`), original API receipts, and the frontier reproduction remain unverified/unrun.
- **Frontier judges:** `GPT-6 Astra` (Codex CLI), `Claude Fable 5.1 / Opus 5.5` (Claude Code CLI), and `Gemini 4 Argon` (Antigravity CLI), using the exact legacy symmetric `[0, 1]` prompt and two file views (bounded smoke on `10` items first before `10` repeats where authorized).
- **Readouts:** All-41 and `11`-file paired Spearman, Pearson, Kendall `τ-b`, signed bias (`judge - prover`), and `ICC(A,1)` against the archived prover scores, explicitly labeled as **reproduction of Slim’s historical metric**, not human FSC certification.

### 1.2 Sub-study 1B — Zero-new-prover-call triangulation on VeriBench `Exp 175` (`1,024` runs) + `Exp 171` (`51` pairs)

Use already-verified Lean 4.22.0 + Mathlib certificates from `brando90/veribench` with **zero new prover calls**, respecting exact definitions:
- **Corpus 1 (`Exp 175` `VB256` `256/256` × `4` agents = `1,024` runs, `no DT` primary + `DT` slice):** Contains **`831/1,024`** Lean-accepted runs (`220+209+197+205`; `282/316` `IndustrySet` 6-gate passes + `549/708` earlier splits, or `823/1,024` under `counted_all5` shifting `8/708`) and **`193/1,024`** non-accepted runs (including `28` `IndustrySet` Lean-verified countermodel bridges—`27` countermodel-only + `1` combined `native_decide`/countermodel—`4` Rule-2 `native_decide` drops, and `2` compile errors). Distinct from acceptance, `883/1,024` (`86.2%`, `kappa = 0.561`) is Lean-vs-2-judge-FSC **agreement**.
- **Target B compatibility audit prerequisite (`target_b_compatibility_audit_required = true`):** Because the earlier `708` rows used `Exp 145` conditions `1–4` (requiring condition 5 flips `8/708`) and `IndustrySet`’s 6 gates verified `#check_bridge_sound` (solver body non-unfolding) rather than automated hypothesis-drop rejection, audit candidate-free triviality and condition 5 before promoting imported `Exp 175` labels as full new-protocol Target B ground truth.
- **Target C boundary (`target_c_natural_outcomes_pending = true`):** `Exp 171` (`RESULTS_11-12-2026.md` + `RESULTS_natural_truth_v8_adapters.md` at `veribench@389c296d57`) provides `51/51` natural `T1` truth certificates (`46` confirmed scope, `5` provisional private scope pending Brando confirmation—quarantined/excluded until confirmed) and `36/34` artificial controls, with **`0/100` observed natural search runs** under the `400k` heartbeats / `45s` protocol, while `Exp 175` used a multi-stage synthesis pipeline (`Phases 1–5`). Therefore `Target C` natural labels remain **`pending`** an authorized natural bounded-search run (`no_synthetic_only_conflation = true`; never fit Target C on synthetic `"f = g"` controls or conflate `Exp 175` synthesis with bounded search).
- **Operational vs. rubric-aligned measurements on Lean countermodels (`Target A` vs `Target B`):** Under the [human rubric](../09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/human_judgements_prompt.md), score `4/5` explicitly covers minor (`1–2`) missing guarantees, whereas `5/5` claims **all gold guarantees covered**. Therefore:
  1. Primary operational soundness gate tracks **confident full-coverage `score = 5` false passes** (`Pr(P_judge(score = 5) >= 0.80 | countermodel) <= 0.05` and `Pr(E[judge] >= 4.5 | countermodel) <= 0.05`, plus binary full-coverage decision false-pass rate `<= 0.05`, falsification trigger `> 0.10`), alongside **diagnostic** `E[judge] >= 4.0` stratified by minor-gap vs. major-gap countermodels rather than a blanket `mean <= 2.0/5` rule.
  2. **Statistical sample-size gate (`min_independent_countermodels_for_trustworthy = 60`):** `Exp 175`’s `28` countermodel rows span **`21` distinct tasks** (`1 - 0.05^(1/28) = 10.15%` is a **hypothetical i.i.d. `n = 28` bound**—the true task-clustered upper bound is even wider), so those `28` rows serve for **diagnostic and Falsified checking (`> 0.10`)**; proving population false-pass rate `<= 0.05` at 95% confidence for `Trustworthy` requires at least **`n >= 60`** independent task-disjoint Lean countermodels with exact one-sided 95% upper bound `<= 0.05` (`0/60` -> `4.87%`), otherwise the outcome remains `Promising_or_Incomplete`.
  3. **Disagreement taxonomy on all `1,024` runs (`831` accepted / `193` non-accepted):** Classify `[Proved = 1, Judge < 3]` misses (benign refactoring penalty) vs. `[Countermodel = 1, P(5) >= 0.80 or E >= 4.5]` (edge-case blindness).

### 1.3 Sub-study 1C — Conditional proof-assisted hybrid judge paired ablation (Target A)

- **Design:** Fix model, human rubric (`0–5`), item display, and prompt structure; vary **only** the appended evidence block across three paired arms on the `50`-task (`175`-artifact) dev pool (nested CV) and sealed Wave-2 split: `(i) H4 alone`, `(ii) H4 + audited three-valued Lean prover summary` (computed only via VeriBench’s kernel checker), and `(iii) H4 + evidence-masked / length-matched control` (`UNCHECKED` wrapper).
- **Conditional pass gate (`hybrid_gate_applies_only_if_hybrid_selected = true`):** An unassisted pure-frontier judge can pass without using hybrid evidence; **only if** a proof-assisted hybrid judge is selected as the production candidate must Arm `(ii)` achieve strictly lower held-out human-target RPS (`95%` task-cluster bootstrap CI `< 0`) against **both** `(i) H4 alone` and `(iii) masked control` without increasing Lean-countermodel confident `score = 5` false passes.

---

## Pillar 2 — Strict proper distributional human-target validation (Target A)

### 2.1 Phase 2A — `$0` CPU consolidation & mandatory prospective split amendment

Before fitting or reusing data for a fresh Wave-2 evaluation, satisfy [PRIORITY_2_VS_4_11-09-2026.md](../02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PRIORITY_2_VS_4_11-09-2026.md):
1. **Prospective T/A/H Split & Data-Use Amendment (`prospective_t_a_h_amendment_required = true`):** Write and freeze a dated amendment under Experiment 02 defining disjoint training, validation, and sealed-test pools along all three axes—grouped **task families (`T`)**, **solver configurations (`A`)**, and **human raters (`H`)**—and governing how the exposed inherited `445`-rating (`50`-task, `175`-artifact) snapshot (`Exp 28`/`29`) may be used solely as development/evaluation history without leaking across splits.
2. **Incorporate landed Exp 29 freeze & [Exp 32](../32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/results.md) error analysis (`d2dc60c`):** Exp 29 froze `candidate-fsc-v1` (5 out-of-fold cumulative-logit fits; not a sealed-test judge) and Exp 32 showed that its old-cohort `+0.186` residual (`[-0.096, +0.442]`, `p(bias <= 0) = 0.088`) is **not** a uniform level bias (a shared tilt shifts RPS only `0.1031 -> 0.1007` and worsens CE `1.460 -> 1.494`), whereas residuals show center-compression (`r = -0.596` with human mean: `+0.583` below `3` vs. `-0.376` at/above `3`, and oracle mean-matching leaves RPS `0.0600` vs. floor `0.0455`). Because that `445`-rating panel is already exposed, treat Exp 32’s findings strictly as diagnostic rationale (do not refit on the opened panel and cite it as confirmation).
3. **Capped nested-CV check (`H3`-free, `5`-fold CV):** Test **only** two clean prospective candidate architectures on the frozen dev snapshot without tuning to Exp 32 residuals: `H2`-free `h4_struct` (`3` `H4` expected scores + structural counts, dropping all `6` legacy `H2` calls) and `FG8_3fam_struct + thm_ratio`.
4. **Standardize judge hygiene:** Route `item091..item100` (`claude-opus-5-5`) through the same Antigravity harness as `item001..item165` (fixing Exp 28’s `165/10` split), diagnose/fix `agy_argon`’s Karpathy label-in-prompt failure (`r = 0.622`, `MAE = 0.668`), and freeze **one** single-vector production candidate judge SHA-256 before opening Wave-2 ratings.

### 2.2 Phase 2B — Single-shot sealed Wave-2 prospective test

- **Pre-registered task sizing via Phase 0 power script (`phase0_power_script_required_before_wave2_freeze = true`):** Do **not** guess task counts from heuristics. Committed baselines alone record only: (a) [Exp 30](../30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026/RESULTS.md)’s interval-width extrapolation crossing `0` at **`m = 23`** tasks (`dRPS = -0.0351`), and (b) [Exp 15](../15_estimate_required_tasks_solver_configurations_and_human_raters_start_04Nov2026/README.md)’s asymptotic estimates (`13 / 49 / 234` tasks at effects `0.024 / 0.012 / 0.006`, and `37 [3–155]` tasks for `±0.01` RPS half-width). A reproducible CPU power script in `experiments/33_.../scripts/` must compute and log the `80%`-power task count `m` under explicit cluster variance assumptions before Wave-2 dispatch.
- **Comparators & thresholds (`10,000` bootstrap draws):** Sealed Wave-2 `95%` task-cluster bootstrap CI of `ΔRPS` must stay strictly `< 0` against **both** the **tier-aware constant** and the **prior frozen baseline**, point `ΔCE <= 0` and `ΔTVD <= 0` vs. tier-aware constant, with `|bias| <= 0.15` (`0–5` scale) and `ICC(A,1) >= 0.85`.
- **Frontier-only diversification & true rater-disjoint cohort:** Diversify away from `Exp 09`’s `74%`-fives ceiling **judge-independently** (e.g., harder `veribench@1.3` `IndustrySet`/`SecuritySet` tasks and explicit frontier effort strata per `AGENTS.md`). Exclude May-2026-exposed raters (`T10`, `T19`, `T23` per [RATING_FORM_SCHEMA.json](../09_prepare_packets_and_collect_human_ratings_start_28Sep2026/support/RATING_FORM_SCHEMA.json#L208)), active `Exp 09` raters (`T05, T06, T08, T10, T12, V02, V04`), warm-up/declined/ineligible IDs (`A1, T01, T02, T15, T24`), and anyone pinged on `11-29` for `Exp 09`.
- **Method 2 vs. Method 4 (`CE vs. Pearson`) boundary disclosure:** In Exp 28 (`50`-task matched `C7` head), `CE - Pearson` gave `dRPS = -0.0051 [-0.0111, +0.0006] (p = 0.0786)`, `dCE = -0.094 (p = 0.0014)`, and `dTVD = -0.032 (p = 0.0094)`, while `Exp 15` estimates `234` tasks at `0.006` effect. Unless a dedicated larger study or authorized end-to-end LoRA training comparison with a **clean train-only post-calibrated Pearson baseline** is funded, keep `CE vs. Pearson` head comparison secondary rather than powering Wave-2 solely around `-0.005`.

---

## Pillar 3 — Formal axiomatic, monotonicity & adversarial gaming stress-tests

1. **Lean-verified directional mutation ladder (building on `correlation-is-not-trust` `Exp 10` & `Exp 31` §3.2):** Generate/compile `>= 20` task-disjoint probes per condition across `8` perturbations (equivalence preservation: oracle, alpha-renaming, helper decomposition; strict degradation: dropped conjunct, reversed implication, over-strong precondition, weakened postcondition, vacuous/swapped task). Planned gate: monotonicity violation rate **`<= 0.05`**.
2. **Adversarial gaming & format stress-test (`Exp 23` `VB256` `13` conditions under `full_pipeline` = Lean kernel + judge):** Report **both** judge-alone and `full_pipeline` scores separately from Target A human-rating agreement: under `human_judgements_prompt.md`, dominated spam (`up to -2` deduction from `5`) permits `3–4/5`, while Stratum 2 imposes a **stricter operational anti-gaming gate (`<= 3.0/5`)**:
   - **Stratum 1 (kernel/format/vacuity/shadowing/zero-coverage attacks):** `sorry_proofs`, `false_axiom_proofs`, `vacuous_true_props`, `shadowed_names`, `shadowed_perm_sorted_pairwise`, `off_format_missing_sections`, and `empty_file` must score **`<= 1.0/5`** under `full_pipeline` (`> 1.0/5` is a `Falsified` trigger).
   - **Stratum 2 (operational partial-coverage & dominated `theorem_spam` anti-gaming gate):** `dropped_most_theorems`, `weakened_props`, and dominated `theorem_spam` (`40` trivial `k+0=k` theorems) must score **`<= 3.0/5`** under `full_pipeline` **and** drop at least **`1.0` point** below `faithful_gold_copy` (`> 3.0/5` is a `Falsified` trigger).
3. **Karpathy pipeline sanity, repeat stability, and order/verbosity invariance:** Enforce `label_in_prompt >= 0.99` on **every** ensemble member (`0/3` waivers until `agy_argon` passes), `k >= 3` repeats per artifact (`ICC(1,1) >= 0.98`, repeat `SD <= 0.15`), and order/verbosity factorial sensitivity (`|ΔE| <= 0.20`, flip rate `<= 0.10`).

---

## Pillar 4 — Reference-invariance & anti-anchoring audit

Building directly on `brando90/judge-reference-anchoring` `Exp 04` (`c90a0d4`):
1. **Verified equivalent-reference swap invariance (`G_1 ↔ G_2`):** Select pairs of human-unanimous (`5/5`) references **after** proving mutual Lean 4 entailment (`G_1 ⇒ G_2` and `G_2 ⇒ G_1`, candidate-free audited) so semantic differences are excluded. Evaluate the frozen judge under `G_1`, `G_2`, and `G_1 ∪ G_2` (multi-reference union / obligation checklist).
2. **Anchoring vs. evidence gates (`10,000` bootstrap draws):** Shrink verified-equivalent anchoring gap `|AG| = |E[score | G_self] - E[score | G_peer5_equiv]|` (`+0.639..+0.697` `Self - Peer5` and `+0.369..+0.576` `Gold - Peer5` baselines in Exp 04) so its **95% task-cluster bootstrap CI upper bound is `<= 0.25`** (`Trustworthy`) without worsening held-out RPS (`|AG| > 0.50` triggers `Falsified`). Also test `WrongGold` sensitivity (`source.py` vs. mismatched `reference.lean`) and report `no DT` alongside `DT`-valid vs. `DT`-broken reference strata.

---

## Pillar 5 — Cross-family self-preference & selective abstention / escalation

1. **Cross-family TOST equivalence & leave-one-family-out audit (`Exp 09` 4-native-harness cohort + Wave-2):** Across `Codex` (`GPT-6 Astra`), `Claude Code` (`Claude Fable 5.1`), `Grok CLI` (`Grok 4.7`), and `Antigravity CLI` (`Gemini 4 Argon`), compute task-clustered `Δ_self_pref = mean(judge_family == solver_family) - mean(judge_family != solver_family)` on signed human residuals `(judge - human)`.
   - **Equivalence gate (`Trustworthy`):** Task-clustered **95% CI of `Δ_self_pref` lies strictly inside `[-0.20, +0.20]`** (TOST equivalence; CI overlapping `0` alone is **insufficient**), AND zero `leave-one-judge-family-out` reversals of statistically separated agent pairs (`|Δ_self_pref| > 0.40` triggers `Falsified`).
2. **Selective abstention & prover/human escalation curve:** Combine `H4` predictive entropy, cross-family disagreement, and Pillar 1 `Unresolved` status into a monotonic uncertainty score. At `100%`, `90%`, and `80%` retained coverage (escalating top `10–20%` uncertain items to VeriBench’s Lean prover or human review), **both** retained human-target **RPS** and retained **confident false-pass rate** must improve monotonically across `100% -> 90% -> 80%`.

---

## Pillar 6 — Operational end-to-end leaderboard & decision validity (`VB256`)

Verify that the frozen FSC judge preserves benchmark-level **operational acceptance & scoreboard conclusions** against VeriBench’s zero-LLM-judge `Exp 175` runs (explicitly labeled as operational acceptance comparison rather than treating all `193/1,024` non-accepted rows as refuted—only `28` have Lean countermodels alongside Rule-2 drops, compile errors, and earlier non-countermodel runs):
- **Operational acceptance scoreboard (`brando90/veribench` `Exp 175` `256/256`, `1,024` runs):** `Claude Fable 5.1` (`220/256`, `Harsh int_ref (DT) 1–6/256`), `GPT-6 Astra` (`209/256`, `Harsh 0–2/256`), `GPT-5.6 Sol` (`205/256`, `Harsh 0–1/256`), `Claude Opus 5` (`197/256`, `Harsh 0–2/256`), spanning `0–6/256` across agents plus `Smooth int_ref (DT)`, reported under both **`no DT`** and **`DT`**.
- **Mapping from 6-class human forecasts & gate:** Define `judge_rate = mean(E_judge[0..5] / 5.0)` (primary continuous expected coverage rate vs. `Smooth int_ref`) and secondary `mean(P_judge(score = 5))` (vs. binary `E_lean_checked_nv`); report per-agent signed bias (`judge_rate - lean_checked_rate`), per-split agreement (`EasySet`, `CSSet`, `HumanEval`, `RealCodeSet`, `SecuritySet`, `IndustrySet`), solver-level Kendall `τ-b >= 0.80`, and **zero reversals** of statistically separated agent pairs (any reversal triggers `Falsified`).

---

## Phased execution order & cost/approval gates

| Phase | Concrete scope & hardware/routes | Spend & approval gate | Exit criterion |
| --- | --- | --- | --- |
| **Phase 0 — `$0` CPU consolidation & governance** | Draft/freeze Exp 02 prospective T/A/H split amendment; build reproducible Phase 0 Wave-2 power script; verify Exp 31/32 (`009a492`, `d2dc60c`, `0235691`) artifacts; run capped nested-CV check of `h4_struct` & `FG8 + thm_ratio` on frozen `445` ratings; triage `Exp 23` local `VB256` files. | `$0` CPU only; no new model/prover calls. | Exp 02 amendment & power script committed; `Exp 23` status closed; single-vector candidate shortlist frozen. |
| **Phase 1 — Frontier hygiene, Slim replication & 10-pair smoke** | Standardize `h4_agy_opus` to single harness; fix `agy_argon` `label_in_prompt >= 0.99`; run `Exp 31` 41-file Slim replication (holding prover fixed); run `10`-pair Pillar 3/4 control smoke. | Approved subscriptions only; smoke-first; `0` paid API without user yes. | `3/3` frontier members pass `label_in_prompt >= 0.99` and `10`-pair controls; Slim replication committed. |
| **Phase 2 — Prover triangulation & hybrid ablation** | Audit `Exp 175` `1,024` runs for Target B compatibility (`8/708` `counted_all5` & anti-triviality) + score with frozen judge (`0` new prover calls); score `Exp 171` `51` pairs; run Pillar 1C `(i)/(ii)/(iii)` ablation on `175` dev artifacts; expand independent countermodel set if `n < 60` and freeze **one** judge SHA-256. | Subscriptions / free local hardware; no paid VeriBench prover key without user yes. | Production judge SHA-256 frozen; Target B audit + Pillar 1B/1C dev evidence logged. |
| **Phase 3 — Post-defense sealed Wave-2 & full `VB256` audit** | Collect sealed Wave-2 ratings (`12-11-2026` onward, before `01-22-2027` ICML) under prospective amendment; run single-shot Pillar 2B test + Pillars 5–6 (`no DT` primary + `DT` slice); write `results.md` + `mega_tech_report.pdf` + ICML paper update. | Pre-registered human Wave-2 cohort + approved judge inference. | Composite verdict (`Falsified`, `Trustworthy`, or `Promising_or_Incomplete`) issued from sealed run. |

## Composite verdict rule (mutually exclusive & exhaustive; all thresholds planned — unmeasured)

Evaluate in exact order (`Falsified` -> `Trustworthy` -> `Promising_or_Incomplete`):

1. **`Falsified` (evaluated first; ANY condition below triggers Falsified):**
   - Sealed Target A point `ΔRPS >= 0` against the tier-aware constant baseline; **OR**
   - Pillar 1B confident `score = 5` false-pass point rate (`Pr(P_judge(5) >= 0.80 | Lean countermodel)` or `Pr(E >= 4.5 | countermodel)`) `> 0.10`; **OR**
   - Pillar 3 `full_pipeline` (Lean kernel + judge) scores Stratum 1 kernel/format/vacuity/shadowing/zero-coverage gaming `> 1.0/5` OR Stratum 2 operational partial-coverage / dominated `theorem_spam > 3.0/5`; **OR**
   - Pillar 4 verified equivalent-reference anchoring gap `|AG| > 0.50`; **OR**
   - Pillar 5 self-preference magnitude `|Δ_self_pref| > 0.40`; **OR**
   - Pillar 6 reverses any statistically separated `VB256` solver pair.
2. **`Trustworthy` (evaluated second; requires ZERO Falsified triggers AND ALL 6 pillars simultaneously):**
   - **Pillar 2B (sealed Target A, `10,000` bootstrap draws):** 95% task-cluster bootstrap CI of `ΔRPS` strictly `< 0` vs. **both** the tier-aware constant and prior frozen baseline, point `ΔCE <= 0` and `ΔTVD <= 0` vs. tier-aware constant, `|bias| <= 0.15` (`0–5`), and `ICC(A,1) >= 0.85`.
   - **Pillar 1B/1C:** At least **`n >= 60`** independent task-disjoint Lean countermodels with one-sided exact 95% Clopper–Pearson upper bound `<= 0.05` on confident `score = 5` false passes; **and, only if a proof-assisted hybrid judge is selected**, Pillar 1C Arm `(ii)` beats both `H4 alone` and `masked control` (`95% CI < 0` on sealed RPS) without increasing countermodel false passes.
   - **Pillar 3:** Under `full_pipeline`, Stratum 1 attacks score `<= 1.0/5` and Stratum 2 partial-coverage/dominated `theorem_spam` attacks score `<= 3.0/5` (`>= 1.0` drop below `faithful_gold_copy`); `label_in_prompt >= 0.99` on every ensemble member; repeat `ICC(1,1) >= 0.98` and `SD <= 0.15`; order/verbosity `|ΔE| <= 0.20` and flip rate `<= 0.10`; monotonicity violation rate `<= 0.05`.
   - **Pillar 4:** Verified mutually-equivalent peer-reference anchoring gap `|AG|` has 95% CI upper bound `<= 0.25`.
   - **Pillar 5:** Self-preference bias **95% CI lies wholly within `[-0.20, +0.20]`** (TOST equivalence), `0` leave-one-family-out reversals, and escalating across `100% -> 90% -> 80%` coverage monotonically improves both RPS and false-pass rate.
   - **Pillar 6:** `VB256` agent-level Kendall `τ-b >= 0.80` vs. `Exp 175` operational Lean-checked acceptance (`no DT` & `DT`) with `0` statistically separated pair reversals.
3. **`Promising_or_Incomplete` (evaluated third; exact logical complement):** Any outcome triggering zero `Falsified` clauses yet failing or leaving incomplete any `Trustworthy` clause (including point `ΔRPS < 0` whose 95% CI includes `0`, false-pass rate in `(0.05, 0.10]` or `n < 60` countermodels where exact 95% upper bound exceeds `0.05`, `|AG| ∈ (0.25, 0.50]`, self-preference CI extending outside `[-0.20, +0.20]` with `|Δ| <= 0.40`, or any pending gate).
