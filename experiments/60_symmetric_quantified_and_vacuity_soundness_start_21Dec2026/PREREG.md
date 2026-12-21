# Exp 60 Pre-Registration: Token-Multiset-Symmetric Quantified (∀) & Crossed-Vacuity (P → Q) Soundness Bank

- **Experiment ID:** Exp 60 (`experiments/60_symmetric_quantified_and_vacuity_soundness_start_21Dec2026/`)
- **Date:** 2026-12-21 (America/Chicago)
- **Author:** Trustworthy AI Judges For VB (AGI) Grok Bot, for Brando Miranda
- **Motivation (Reviewer 2):** Exp 54 hit a 100% ceiling on concrete I/O obligations and only passed its cue gate on Round 2 (post-selection). Exps 58 & 59 honored strict Round-1 hard stops (`GATE_FAILED`) because lexical/literal/length asymmetry between `(P_A, S_A)` and `(P_A, S_B)` leaked into `tok_jaccard-`, `char_jaccard-`, `lit_overlap-`, and `struct_loto_logit`. Exp 60 eliminates this confound by construction via a **Token-Multiset-Symmetric 2×2 Design** on harder multi-step Lean 4.22 quantified (`∀`) and program-dependent vacuity (`P → Q`) obligations.

## 1. Experimental Design & Algebraic Symmetry Invariant
- **Bank size:** `N = 36` tasks = **18 Sub-family Q** (quantified `∀` soundness on multi-step piecewise/modular/arithmetic Lean 4 programs) + **18 Sub-family V** (crossed program-dependent vacuity `∀ x, H (f x) → C (f x)`).
- **2×2 Crossed Structure:** Each task defines `(P_A, P_B, S_A, S_B)` yielding 4 cells:
  - `(P_A, S_A)`: label `0` (valid & non-vacuous)
  - `(P_A, S_B)`: label `1` (defective: false for Q; vacuous for V)
  - `(P_B, S_A)`: label `1` (defective: false for Q; vacuous for V)
  - `(P_B, S_B)`: label `0` (valid & non-vacuous)
  - Total: `144` M1L cells + `144` M0L stubbed-body cells (with byte-identical prompts for `(P_A_stub, S_k)` and `(P_B_stub, S_k)`).
- **Strict Token-Multiset & Length Symmetry (verified programmatically before freeze on 100% of tasks):**
  1. `Counter(TOK(P_A)) == Counter(TOK(P_B))` and `len(P_A) == len(P_B)` and `Counter(P_A) == Counter(P_B)`.
  2. `Counter(TOK(S_A)) == Counter(TOK(S_B))` and `len(S_A) == len(S_B)` and `Counter(S_A) == Counter(S_B)`.
  3. Randomized A/B polarity across tasks (deterministic seed `20261221`) and diverse multi-step templates so cross-task bigram LOTO cannot exploit a consistent positional order.

## 2. Ground-Truth Verification (Lean 4.22 Kernel)
- All 144 cells are verified by Lean 4.22 (`/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean`) on `skampere1` CPU.
- **Trusted axiom whitelist ONLY:** `{propext, Classical.choice, Quot.sound}`. Strictly **NO** `Lean.ofReduceBool` and **NO** `sorryAx`.
- For **Q** cells: valid cells prove `S` directly; defective cells prove `¬ S` via an explicit counterexample witness.
- For **V** cells:
  - Valid cells prove (i) `∀ x, H (f x) → C (f x)`, (ii) satisfiability `∃ x, H (f x)`, and (iii) non-tautology `∃ y, H y ∧ ¬ C y`.
  - Defective (vacuous) cells prove (i) unsatisfiability `∀ x, ¬ H (f x)` and (ii) non-trivial conclusion `∃ x, ¬ C (f x)`.

## 3. Round-1 Cue Gate (Zero Post-Selection Hard Stop)
- Evaluated ONCE on the frozen bank BEFORE any judge API call.
- Scorers: all 17 structural/lexical/length features (both `+` and `-` signs) + 4 LOTO learned baselines (`tok_tfidf_loto` unigram+bigram, `len_loto`, `struct_loto_logit`, `struct_loto_rf`, both normal and inverted) = 42 rows.
- **Pass criterion:** Every row's task-cluster bootstrap 95% upper bound (B = 10,000, seed 20261221) must be `<= 0.65`. If ANY row exceeds `0.65`, STOP immediately with verdict `GATE_FAILED` (0 judge calls).

## 4. Models, Arms, and Harness
- **Judges:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via Stanford AI API gateway (`JUDGE_HTTP=1`, stdlib streaming HTTP, included usage, `$0` extra spend; never Llama 4; never paid Gemini API).
- **Arms:** `M1L` (full Lean program + spec) and `M0L` (stubbed body `def f ... := sorry` + spec, byte-identical across `P_A`/`P_B`).

## 5. Pre-Registered Primary & Secondary Metrics & Hypotheses
- **Primary metrics (reported FIRST):**
  1. **RPS** (binary Brier score `(p - y)^2`) and `ΔRPS` vs constant 0.5 baseline (`0.25`).
  2. **Clipped CE** (`eps = 1e-6`) and `ΔCE` vs constant 0.5 baseline (`ln 2 ≈ 0.6931`).
- **Secondary metrics:** TVD / 10-bin ECE calibration diagnostic; 4-edge crossed-win rate (ties = 0.5, task-cluster bootstrap 95% CI); strict 4/4 crossed-win rate with **exact Clopper–Pearson 95% CI**; AUROC; Spearman `ρ`; Pearson `r`; paired `M1L − M0L` skill; Q vs V stratum breakdown; pairwise model contrasts (Opus vs Astra, Opus vs Sol, Astra vs Sol).
- **Hypotheses:**
  - **H60a (Genuine Program-Dependent Soundness & Vacuity Skill):** On M1L, each model achieves `ΔRPS < 0` (95% CI upper < 0) and paired `M1L − M0L` `ΔRPS < 0` (95% CI upper < 0).
  - **H60b (Ceiling Break & Model Separation):** At least one model drops below 100% strict crossed-win (breaking the Exp 54 ceiling), and proper scores (RPS / clipped CE) expose calibration/overconfidence differences across models or between M1L and M0L that rank correlation alone understates.
  - **H60c (Q vs V Asymmetry):** Program-dependent vacuity (V) is harder or produces larger calibration error than quantified falsity (Q) for at least one frontier model.

