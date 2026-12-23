# Experiment 73 — Pre-Registration: Cross-Family Ensembles & Lean-4.22-Verified Witness-Producing Neuro-Symbolic Judge

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/`
- **Spend & Compute:** `$0.00` extra API spend via local included subscriptions (`claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high` via `agy`, hardened `cli_lanes.py` with nested-brace JSONDecoder).
- **Verification:** Local Lean `4.22.0` (standalone for Exp 70 cells; `lake env lean` in read-only Exp 09 Mathlib project for Exp 71 cells), axioms strictly subset of `{propext, Classical.choice, Quot.sound}` ONLY (zero `sorryAx`, zero `Lean.ofReduceBool`).

## 1. Scientific Motivation (Constructive Path Forward for Reviewer 2 & Sanmi Koyejo)
1. **Part A — Cross-Family Ensembling (`0` LLM calls):** Does pooling forecasts across all three frontier companies (`claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`) via linear probability pooling or log-odds pooling reduce RPS/CE and eliminate worst-case single-model errors across Experiments 68, 69, 70, and 71? *(Scope note: Exp 09's `item001..item100` generator-family blinding key is intentionally sealed outside public git, so within-task self-family bias on Exp 09 is not unblinded here.)*
2. **Part B — Constructive Neuro-Symbolic Witness-Producing Judge (`64` requests/model × 3 = `192` total):** Rather than treating a fallible LLM judge as a black-box oracle, we require the judge—whenever it claims a specification is unsound (`verdict == "unsound"`)—to emit a concrete Lean 4 counterexample argument instantiation (`witness_lean`) that Lean 4.22.0 deterministically checks!
   - **Bank (`64` items):** `32` Exp 70 real algorithmic cells (`16` tasks × `(A, S_A)` sound + `(A, S_B)` unsound) + `32` Exp 71 real VeriBench VB256 cells (`16` tasks × `gold_equiv_rewrite` sound + `subtle_unsound` unsound, evaluated reference-free `M1` with real Python + candidate Lean spec).
   - **Key Metrics:**
     - **Certified Precision (False-Alarm Rate of Lean-Verified Flags):** Fraction of sound control specs (`y = 1`) for which Lean 4.22.0 accepts a disproof witness (mathematically `0.0%` by Lean kernel soundness).
     - **Witness Recall vs. Unverified Flag ("Bluff") Rate:** On true unsound specs (`y = 0`), fraction where the judge produces a Lean-verified witness vs. flags `p_sound < 0.5` without a Lean-verified witness.
     - **Paired Score Effect (`witness_prompt - blind_prompt`):** Exact `2^k` paired task sign-flip test comparing `p_sound` RPS/CE under witness-requesting prompting vs blind zero-witness prompting from Exps 70 & 71.

## 2. Pre-Registered Hypotheses
- **H73a (Cross-Family Ensemble Dominance/Protection):** Across Exps 68, 69, 70, and 71, linear or log-odds 3-company pooling strictly beats the worst individual model (`Holm p < 0.05`) and matches or improves upon the median model without catastrophic tail CE.
- **H73b (Zero-False-Alarm Certified Witness Precision):** Lean-4.22-checked witness flags achieve `0/32` (`0.0%`, CP95 `[0.000, 0.109]`) false alarms on every model while recovering non-trivial verified witness recall (`> 50%` on Exp 70 real algorithmic unsound specs).
- **H73c (Witness-Requesting Calibration/Score Effect):** Tests whether requiring concrete Lean counterexample witnesses improves or degrades `p_sound` RPS relative to blind judging (two-sided paired task sign-flip test, Holm `m = 3`).
