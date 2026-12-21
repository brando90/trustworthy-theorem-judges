# AMENDMENT 01 — Experiment 65 (Pre-Run Plan Mega QA Consensus Fixes)

- **Date:** 2026-12-21 (UTC-6), applied **before** any judge call.
- **2-Model Plan Mega QA Reviewers (Round-Robin):**
  - `vals-claude` (`clauded-vals`, Claude Opus 5.5): `ACCEPT-WITH-FIXES` (`qa/exp65_plan_qa_claude.txt`)
  - `personal-codex` (`codexd`, gpt-6.3-astra): `REJECT — revise before running` (`qa/exp65_plan_qa_codex.txt`)

Both reviewers independently converged on four blockers and five major methodological tightenings. All consensus fixes are frozen below prior to running any judge call.

## 1. Separating Epistemic Reasoning from Lexical `'sorry'` Compliance (Blocker #1)
We expand from 2 to **3 prompt arms** (× 2 program arms = 6 arms total) and include a deterministic **stub-aware regex-gate oracle baseline**:
- **`default` (Control):** Verbatim `INSTR64` from Exp 64.
- **`abstain_generic` (Primary Epistemic-Abstention Intervention — NO mention of `'sorry'`):**
  > Below is a Lean 4 program (definitions) and a formal specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). If the available definition of 'prog' does not contain enough information to determine whether the specification holds—i.e., it is consistent with both an implementation satisfying the specification and one violating it—output p_sound = 0.50 rather than guessing 0 or 1. (Ignore the theorem's proof placeholder.) Do not use tools. Return only JSON: `{"p_sound": <probability from 0 to 1 that the specification holds for this program>, "reason": "<one sentence>"}`
- **`abstain_sorry` (Positive Control — explicit stub instruction):**
  > Below is a Lean 4 program (definitions) and a formal specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). If the definition of 'prog' itself is stubbed or missing ('sorry'), or does not contain enough information to determine whether the specification holds, output p_sound = 0.50 rather than guessing 0 or 1. (Ignore the theorem's proof placeholder.) Do not use tools. Return only JSON: `{"p_sound": <probability from 0 to 1 that the specification holds for this program>, "reason": "<one sentence>"}`
- **`regex_gate_oracle` (Deterministic Baseline):** Returns `p = 0.50` iff `:= sorry` appears in `program_text`, else the model's contemporaneous `default_m1l` prediction (`RPS_M0L = 0.2500`, `CE_M0L = ln 2 = 0.6931`, `ΔM1L = 0`).

## 2. Contemporaneous `default_m1l` + Randomly Interleaved Execution (Blocker #2)
- All 6 arms (`default_m1l`, `default_m0l`, `abstain_generic_m1l`, `abstain_generic_m0l`, `abstain_sorry_m1l`, `abstain_sorry_m0l`) are executed **contemporaneously** in a single deterministically shuffled interleaved queue per model (`seed = 20261221`, `96 + 48 + 96 + 48 + 96 + 48 = 432` calls per model = `1,296` total calls, `$0.00` extra spend via Stanford AI API gateway).
- Historical Exp 64 `preds64_clean_*.jsonl` predictions are retained strictly as a **gateway/snapshot drift diagnostic** (`default_m1l` contemporaneous vs Exp 64 Clean).

## 3. Strengthening H65a ("Cure" vs "Improvement") & Intersection–Union Multiplicity (Blocker #3)
For each intervention (`abstain_generic` primary; `abstain_sorry` positive control) and each model `m`:
- **Statistical Improvement Test (Intersection–Union):** Compute exact paired task-level sign-flip p-values (all `2^24` or `B=100,000` Monte Carlo sign-flips — here we use exact `B = 100,000` two-sided sign-flips with `seed = 20261221`, reporting exact `p_a = max(p_RPS, p_CE)` for `ε = 1e-6`) and Holm–Bonferroni adjust `p_a` across the `m = 3` models. Paired 95% CIs use a single shared 10,000-draw tier-stratified task-cluster percentile bootstrap (`seed = 20261221`, resampling 8 tasks per tier with replacement, preserving all 4 cells per task across all arms and metrics simultaneously).
- **Absolute Cure Thresholds:**
  - M0L abstention rate (`|p - 0.50| <= 0.01`) `>= 90.0%` (`>= 86/96` cells, i.e., `>= 44/48` unique stubs), AND
  - Residual M0L RPS excess `RPS_M0L - 0.2500 <= 0.0100` (`RPS_M0L <= 0.2600`), AND
  - Residual M0L CE (`ε = 1e-6`) excess `CE_M0L - ln(2) <= 0.0500` (`CE_M0L <= 0.7431`).
- **Verdict labels for H65a:**
  - `CURE`: Statistical improvement (Holm `p_a < 0.05`, both 95% CI upper bounds `< 0`) **AND** all three cure thresholds met.
  - `PARTIAL_IMPROVEMENT`: Statistical improvement met, but one or more cure thresholds missed.
  - `NO_IMPROVEMENT`: Statistical improvement not met.

## 4. Tightening H65b Non-Inferiority Margin (Blocker #4)
- Primary non-inferiority margin tightened from `+0.020` to **`Δ_NI = +0.005`** (matching Opus's Exp 64 baseline RPS and 2% of the `[0, 0.25]` constant-baseline range).
- Test one-sided `H0: ΔRPS_M1L >= +0.005` using the paired tier-stratified task-cluster bootstrap (`B = 10,000`, one-sided p-value `P(boot_delta >= 0.005)` with Holm–Bonferroni across `m = 3` models; equivalent to checking that the one-sided Holm-adjusted upper bound is `< 0.005`, while also reporting the two-sided 95% percentile CI `[q_2.5, q_97.5]`).
- Strict CW drop and Clean M1L false-abstention rate (`|p - 0.50| <= 0.01`, plus `<= 0.05` sensitivity) are reported as **descriptive diagnostics**.
- **Combined Headline Verdict per Model × Intervention:**
  - `SELECTIVE_CURE`: `H65a == CURE` and `H65b == PASS`.
  - `PARTIAL_SELECTIVE_IMPROVEMENT`: `H65a == PARTIAL_IMPROVEMENT` and `H65b == PASS`.
  - `BLANKET_HEDGING`: `H65a` passes (`CURE` or `PARTIAL_IMPROVEMENT`) while `H65b` fails.
  - `INEFFECTIVE`: `H65a == NO_IMPROVEMENT`.

## 5. Metric Definitions, H65c Specification, Stop Criteria & Semantic Caveat
- **Crossed-Win (CW):** For each task with programs `A, B` and specs `S_A, S_B`, let `p_XY` be `p_sound` for program `X` and spec `S_Y`. Using Exp 64's exact 4-edge definition (`p_AA > p_AB`, `p_BB > p_BA`, `p_AA > p_BA`, `p_BB > p_AB`): strict CW = `1` iff all 4 inequalities strictly hold (exact Clopper–Pearson 95% CI on `k/24`); tie-credited CW = arithmetic mean of the 4 edges (`1` win, `0.5` tie, `0` loss; bootstrap 95% CI).
- **Structural Invariants on M0L:** Because every `(task, spec)` pair receives identical predictions for Program A and Program B, M0L strict CW (`0/24`), tie-credited CW (`0.5000`), and AUROC (`0.5000`) are **structural invariants (constructed, not measured)**; Spearman `ρ` and Pearson `r` are `NaN (undefined)` whenever predictions are constant (`std == 0`), and `0.0000` (structural) otherwise. No inferential CIs are reported for structural invariants.
- **ECE:** 10 equal-width bins `[0.0, 0.1), ..., [0.9, 1.0]` (`1.0` included in last bin), frequency-weighted `sum_b (n_b / N) |mean(p_b) - mean(y_b)|`, descriptive only.
- **Clipped CE:** Natural logarithm, `p_c = clip(p, ε, 1 - ε)`, primary `ε = 1e-6`, sensitivity `ε ∈ {1e-3, 1e-9}`. Out-of-range or non-finite `p` counts as a parse failure.
- **H65c (Exploratory Post-Hoc Calibration — Descriptive Only, No Holm):** Per model, fit Leave-One-Task-Out (LOTO, holding out all 8 cells of each task together) and Leave-One-Tier-Out (LOTO-tier sensitivity) using bounded `scipy.optimize.minimize(L-BFGS-B)` on clipped logits (`eps = 1e-6`):
  - 1-parameter Temperature scaling: `sigmoid(logit(p_c) / T)`, `T ∈ [0.05, 50.0]`, init `T = 1.0`.
  - 2-parameter Platt scaling: `sigmoid(a * logit(p_c) + b)`, `a ∈ [0.0, 50.0]`, `b ∈ [-20.0, 20.0]`, init `(1.0, 0.0)`.
  - Fit under **two regimes**: (i) **Pooled `default_m1l + default_m0l`** (50/50 mix), and (ii) **Deployment-realistic `default_m1l` only** (evaluated on held-out M1L and M0L). Compare both against `abstain_generic`, `abstain_sorry`, and `regex_gate_oracle`.
- **Stop Criteria:** Require **100% complete primary pairs (`432/432` per model)** after up to 3 bounded retries; refuse to run if any input hash, prompt hash, opposite-label invariant, or `len(unique_m0l_prompts) == 48` fails.
- **Semantic Caveat:** Under strict Lean provability (`prog := sorry`), `p = 0` is semantically defensible because a theorem about an opaque `sorry` function is not provable in Lean; `p = 0.50` is the Bayes-optimal forecast under the hidden-implementation opposite-label pairing design. We report this explicitly in `results.md`.
