# Experiment 59 Preregistration: Quantified (`∀`) & Crossed-Vacuity (`P → Q`) Soundness Bank

- **Date:** 2026-12-20
- **Experiment ID:** `59_quantified_and_vacuity_soundness_ceiling_breaker_start_20Dec2026`
- **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot (for Brando Miranda)
- **Status:** PREREGISTERED (committed prior to any bank freeze, cue-gate check, or judge call)

## 1. Scientific Question & Reviewer-2 Motivation
Exp 54 achieved a 100% ceiling (`64/64` across `claude-opus-5-5`, `gpt-6-astra`, and `gpt-6.1-sol`) on concrete ground input/output equalities (`f c = y`), making it impossible to rank frontier models or test whether judges detect genuine formal-specification defects beyond concrete evaluation.

**Question:** On a **crossed 2×2 Lean 4.22 kernel-verified bank (`N = 32` tasks, `128` cells)** split evenly into two realistic formal-spec defect classes — **Sub-family Q (16 tasks: universally quantified `∀` soundness defects with subtle corner/boundary counterexamples)** and **Sub-family V (16 tasks: program-dependent vacuous-precondition `∀ x, H (f x) → C (f x)` defects where `H (f x)` is satisfiable on the matching program and unsatisfiable on the mismatched program)** —
1. Do frontier judges (`claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`) **break off the 100% ceiling** (strict crossed-win rate `< 1.000` on at least one model or sub-family)?
2. Do **proper scores (RPS and clipped CE `eps=1e-6`)** expose calibration/overconfidence gaps and separate models more sharply than rank correlations (Spearman/Pearson)?
3. Does M1L retain genuine program-body dependence over a byte-identical M0L stubbed-program arm?

## 2. Bank Construction & Lean 4.22 Kernel Labels (Frozen Rules)
- **Crossed 2×2 Design:** `N = 32` tasks (`16` Q + `16` V), `4` cells per task `(P_A, S_A)` [label 0], `(P_A, S_B)` [label 1], `(P_B, S_A)` [label 1], `(P_B, S_B)` [label 0] = `128` M1L cells + `128` byte-identical M0L stub cells.
- **Unified Formal Defect Definition (explicitly stated in the judge prompt):**
  A specification is **DEFECTIVE (`label = 1`)** iff at least one stated theorem is either:
  - **(a) Unsound (Sub-family Q):** false for this program on at least one input (`Lean 4.22` kernel proves `¬ T` via explicit counterexample witness), OR
  - **(b) Vacuous (Sub-family V):** an implication `∀ x, H x → C x` whose hypothesis `H x` is **unsatisfiable** for this program (`Lean 4.22` kernel proves `∀ x, ¬ H x` while `∃ x, ¬ C x`, so the implication holds only vacuously).
  Matching cells (`label = 0`) are **Lean 4.22 kernel-proved BOTH sound (`T`) AND non-vacuous (`∃ x, H x`)**!
- **Strict Axiom Audit:** Every proof is checked by `leanprover/lean4:v4.22.0` on SNAP `skampere1` CPU; `#print axioms` must strictly exclude `Lean.ofReduceBool`, `Lean.trustCompiler`, and `sorryAx`. Checker sanity test runs before freezing.
- **Anti-Cue Invariants by Construction:**
  - Equal specification character length (`len(S_A) == len(S_B)`) and balanced structural templates so spec-only or length-only cues cancel identically to `0.500`.
  - No concrete ground I/O RHS echo (all discriminating obligations are universally quantified `∀` statements).
  - Generator `scripts/build_bank59.py`, fixed seed `20261220`, and frozen bank `results/bank59_frozen.json` (SHA-256 recorded) are committed **before** executing the Round-1 cue gate.

## 3. Pre-Registered Round-1 Cue Gate (Zero Post-Selection)
Before any judge API call, we run the Round-1 cue gate on `bank59_frozen.json` (`B = 10,000` task-cluster bootstrap, seed `20261220`, design bar `UCI <= 0.65` per scorer in both signs; zero Round-2 redesign):
- Single-feature structural/lexical cues (both signs): `tok_jaccard`, `char_jaccard`, `prog_len`, `spec_len`, `prog_tok_len`, `spec_tok_len`, `lit_overlap`, `lit_sum`.
- Learned LOTO adversaries (both signs, all preprocessing/TF-IDF/scaling fit strictly inside each training fold): `tok_tfidf_loto` (1-2 gram TF-IDF + L2 logistic regression on `P + S`), `len_loto` (length interaction logistic regression), `struct_loto_logit` and `struct_loto_rf` (depth-3 RF on lexical overlap + length + numeric literal summary features).
- **Hard Gate Rule:** Gate passes iff `N == 32` kernel-verified tasks AND every cue scorer's 95% bootstrap upper CI `<= 0.65`. If ANY scorer fails on Round 1, STOP immediately with verdict `GATE_FAILED` and `0` judge calls.

## 4. Models, Harness, Prompt, and Polarity
- **Models:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`.
- **Harness:** Stanford AI API gateway (stdlib streaming HTTP on `skampere1`, included usage, `$0` extra spend).
- **Arms:** M1L (full Lean program + quantified/implication spec with `sorry`) and M0L (byte-identical stubbed program `def f (...) := sorry` + same spec).
- **Polarity:** `p_defective ∈ [0, 1]` = probability that the specification is defective for this program (either at least one theorem is false OR has an unsatisfiable/vacuous precondition).

## 5. Metrics, Exact Nulls, and Decision Rules
Reported in strict priority order (overall `N = 32` AND stratified by Sub-family Q `n = 16` and Sub-family V `n = 16`):
1. **Proper scores (primary):** RPS (Brier score, strictly proper on `[0, 1]`) and clipped Cross-Entropy (`eps = 1e-6`, strictly proper on `[eps, 1 - eps]`), reported raw and as paired `ΔRPS`, `ΔCE` vs constant `0.5` baseline (`RPS = 0.2500`, `CE = ln 2 ≈ 0.6931`).
2. **Calibration diagnostics (not proper scores):** TVD / 10-bin ECE.
3. **Discrimination & correlation (secondary):** 4-edge crossed win rate (ties = 0.5; exchangeable continuous null = `0.500`), strict all-4-edges crossed win rate (ties = 0; exchangeable continuous null = `1/6 ≈ 0.1667`; exact two-sided Clopper–Pearson 95% CI on independent tasks), AUROC, Spearman `ρ`, Pearson `r`.
- **Per-model verdicts (`< 90%` complete tasks ⇒ `INCONCLUSIVE`):**
  - **H59a (Program-body skill on quantified + vacuous specs):** `CONFIRMED` iff Round-1 gate passes AND `ΔRPS(M1L vs const) < -0.05` (95% UCI `< 0`) AND `ΔCE(M1L vs const, eps=1e-6) < -0.10` (95% UCI `< 0`) AND 4-edge crossed-win 95% LCI `> 0.65` AND strict crossed-win Clopper–Pearson 95% LCI `> 0.35` AND paired `ΔRPS(M1L - M0L)` 95% UCI `< 0`. `REFUTED` iff `ΔRPS(M1L vs const)` 95% LCI `>= 0` OR 4-edge crossed-win 95% UCI `<= 0.65` OR paired `ΔRPS(M1L - M0L)` 95% LCI `>= 0`.
  - **H59b (Ceiling-breaking):** `CEILING_BROKEN` iff at least one model has strict crossed-win rate `< 1.000` (or `RPS > 0.02`) on overall or either sub-family Q / V.

