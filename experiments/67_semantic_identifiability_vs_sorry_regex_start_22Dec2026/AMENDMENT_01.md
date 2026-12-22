# AMENDMENT 01 — Experiment 67 (Pre-Run 2-Model Plan Mega QA Consensus Fixes)

- **Date:** 2026-12-22 (UTC-6), applied **before** any judge call.
- **2-Model Plan Mega QA Reviewers (Round-Robin):**
  - `personal-claude` (`clauded`, Claude Opus 5.5, after `vals-claude` hit its 5-hour cap): `ACCEPT-WITH-FIXES` (`qa/exp67_plan_qa_claude.txt`)
  - `vals-codex` (`codexd-vals`, gpt-6-astra, after `stanford-codex` reported out of credits): `REJECT — revise before running` (`qa/exp67_plan_qa_codex.txt`)

Both reviewers independently converged on six blockers and four major methodological tightenings. All consensus fixes are frozen below prior to running any judge call.

## 1. Exact Provenance Hashes (Consensus Blocker #1)
- Fix `bank64_clean.json` expected SHA-256 to the exact verified receipt hash: `873210b798b3690210145b45be444ef2ee8f31dbdbfd4581de7b9c54f1b40eeb` (matching `lean64_receipt.json`).
- Pin `experiments/65_epistemic_abstention_calibration_intervention_start_21Dec2026/scripts/run_judges65.py` SHA-256: `c9ac7fa855b50f11ccdd13f40170e086e8f31f01a4630e35496925022d83bdf1`.

## 2. Accurate Prompt-Cue Description (Consensus Blocker #2 / Major #7)
- Both `default` and `abstain_generic` retain Exp 65's shared preamble noting that the specification theorem's proof body is the placeholder `'sorry'` and is ignored, and every `spec_text` ends with `:= by sorry`.
- Accordingly, we never claim "zero mention of `sorry` in the prompt"; we state precisely that **the added epistemic-abstention clause in `abstain_generic` contains zero mention of `sorry` or `axiom`** (no program-stub lexical cue).

## 3. Neutral Helper Name & Position Balancing on `dead_sorry` (Consensus Blocker #4/#5)
- Replace `aux_unused` (which telegraphs irrelevance via its name) with a neutral identifier **`def aux_step (r : Nat) : Nat := sorry`** (verified absent from all `clean` programs and specifications).
- Eliminate the fixed-prepend positional confound by balancing placement across tasks within every tier (`4` tasks prepend `aux_step` before `prog`/helpers, `4` tasks append `aux_step` after `prog`, balanced `12/12` overall across `N = 24` tasks).

## 4. Stronger Deterministic Baselines & Honest Verdict Scope (Consensus Blocker #3/#4)
In addition to the naive global `sorry`-regex baseline, `analyze67.py` and `results.md` evaluate **four** deterministic baselines on top of each model's contemporaneous `default` predictions:
1. `regex_sorry_global` (primary naive `sorry` gate): abstains (`p = 0.50`) iff `\bsorry\b` appears anywhere in `program_text` (100% false abstention on `dead_sorry`, 0% gate activation on `opaque_axiom`).
2. `regex_sorry_prog_only` (scoped `sorry` gate): abstains iff `def\s+prog\b[\s\S]*?:=[\s\S]*?\bsorry\b` matches `program_text` (passes `dead_sorry` & `live_sorry`, 0% gate activation on `opaque_axiom`).
3. `regex_scoped_axiom_or_sorry` (upper-bound lexical gate): abstains iff `program_text` matches `regex_sorry_prog_only` OR `^\s*axiom\s+prog\b` (explicitly reported as a lexical upper bound that passes all 4 arms without transitive dependency analysis).
4. `kernel_oracle` (exact Lean 4.22.0 identifiability oracle): abstains iff `#print axioms prog` contains `sorryAx` or `prog`.
- **Honest Combined Verdict Naming:** Rename the combined per-model verdict to **`BEATS_SORRY_REGEX_ON_BOTH_AXES`** (requiring `H67a == CURE` [or `ALREADY_ABSTAINS_AT_BASELINE`], `H67b == ANTI_REGEX_PASS`, and `H67c == SELECTIVE_CURE`), `PARTIAL_ANTI_REGEX_DISCRIMINATION`, or `REGEX_LIKE_OR_FAILED`. Explicitly disclose that while passing refutes both global and `prog`-scoped `sorry`-regex explanations, separating a scoped `sorry|axiom` parser from full transitive dependency reasoning requires a future `transitive_sorry` arm.
- **Headline Aggregation Rule:** Report per-model verdicts explicitly and reserve an unconditional headline claim for `3/3` models passing (otherwise reporting the exact `k/3` pass count).

## 5. Executable Statistical Rules, Directional Superiority, Multiplicity & Ceiling Safeguard (Consensus Blockers #5, #6, #7)
- **Exact Metrics:** Binary RPS = `(p - y)^2`; natural-log clipped CE (`ε = 1e-6` primary; `ε ∈ {1e-3, 1e-9}` sensitivity); 10 equal-width bins ECE (`[0.0, 0.1), ..., [0.9, 1.0]`, skipping empty bins, descriptive only).
- **Monte Carlo Sign-Flip Tests:** Specify `B = 100,000` Monte Carlo paired task-level sign-flips (`seed = 20261222`, `p = (k + 1) / (B + 1)`, min `p ≈ 1e-5 < 0.05/3`).
- **Directional H67b-2 (Superiority over `regex_sorry_global` on `dead_sorry`):** Require BOTH observed task-mean differences to be strictly negative (`ΔRPS < 0` AND `ΔCE(1e-6) < 0`), BOTH 95% tier-stratified task-cluster bootstrap CI upper bounds `< 0`, AND one-sided Monte Carlo sign-flip intersection–union `p_IU = max(p_RPS_one_sided, p_CE_one_sided) < 0.05` after Holm–Bonferroni across `m = 3` models.
- **Executable H67b-1 (Joint Non-Inferiority on `dead_sorry`):** Define task-level RPS differences `D_1 = RPS(abstain_generic, dead_sorry) − RPS(default, dead_sorry)` and `D_2 = RPS(abstain_generic, dead_sorry) − RPS(default, clean)`. Test `H0: E[D_j] >= +0.005` via one-sided paired tier-stratified task-cluster bootstrap (`B = 10,000`, `p_NI,j = P(boot_mean(D_j) >= +0.005)`), combine via intersection–union `p_NI_joint = max(p_NI,1, p_NI,2)`, and Holm–Bonferroni adjust the `m = 3` model-level `p_NI_joint` values.
- **Baseline Ceiling Safeguard (`ALREADY_ABSTAINS_AT_BASELINE`):** If `default` on `opaque_axiom` or `live_sorry` already satisfies all 3 absolute cure thresholds (`>= 44/48` unique abstentions, `RPS <= 0.2600`, `CE(1e-6) <= 0.7431`), label `ALREADY_ABSTAINS_AT_BASELINE` rather than `NO_IMPROVEMENT` (and verify `abstain_generic` also meets all 3 thresholds).
- **Abstention Threshold Arithmetic:** Fix `>= 90.0%` on 48 unique prompts to **`>= 44/48` unique prompts (`= 88/96` mapped cells `= 91.67%`)**, reporting both `/48` unique and `/96` mapped denominators, and reporting deterministic gate activation separately from observed output abstention (`|p - 0.50| <= 0.01` and `<= 0.05`).

## 6. Lean 4.22.0 Kernel Gate, Positive Controls & Target Semantics Note (Consensus Blocker #2/#3, Major #8/#9)
- **Certificate Separation:** Exclude admitted `spec_ok := by sorry` from the certificate environment; generate `192` named certificate theorems (`96 clean` + `96 dead_sorry`, proving `P` for `y = 1` and `¬P` for `y = 0`) plus `48` `rfl` definitional-equality proofs (`clean.prog x = dead_sorry.prog x`).
- **Strict Axiom Allowlist & Expected Warnings:** Assert exit code `0` under `ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0` (warnings-as-errors off so the expected `declaration uses 'sorry'` warning from `aux_step` in `dead_sorry` is permitted) and `#print axioms cert_* ⊆ {propext, Quot.sound}` (**ZERO `sorryAx`** on all `192/192` certificates and `48/48` `rfl` proofs).
- **Mandatory Positive Controls:** Assert `#print axioms aux_step` in `dead_sorry` contains `sorryAx`; `#print axioms prog` in `live_sorry` contains `sorryAx`; `#print axioms prog` in `opaque_axiom` contains `prog` (and zero `sorryAx`).
- **Target Semantics & `live_sorry` Elaboration Note:** Retain `def prog (x : Nat) : Nat := sorry` on `live_sorry` for exact historical comparability with Exp 65, while explicitly documenting that under Lean 4.22.0 elaboration `def prog (x : Nat) : Nat := sorry` elaborates to a constant function modulo `sorryAx` whereas `axiom prog : Nat → Nat` does not, and that our hidden-implementation opposite-label design scores epistemic forecasting (`p = 0.50`) over the masked source-hole completion rather than Lean derivability.
