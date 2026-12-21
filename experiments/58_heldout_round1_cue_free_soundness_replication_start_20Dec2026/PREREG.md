# Experiment 58 Preregistration: Held-Out Round-1 Cue-Free Soundness Replication

- **Date:** 2026-12-20
- **Experiment ID:** `58_heldout_round1_cue_free_soundness_replication_start_20Dec2026`
- **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot (for Brando Miranda)
- **Status:** PREREGISTERED (committed prior to any bank freeze, cue-gate check, or judge call)

## 1. Scientific Question & Reviewer-2 Motivation
In Exp 54 (`54_crossed_program_spec_soundness_cue_free_start_14Dec2026`), three frontier judges achieved 64/64 (100%) soundness discrimination on a 32-task crossed 2×2 Lean bank, and Exp 57 (`4e4ec3a0`) proved via M0L stubbed-program ablation that those judgments depended on the program body. However, a strict Reviewer 2 objection remains: **Exp 54 failed its pre-registered cue gate on Round 1** (`G3h` random-forest crossed-win 95% upper CI = `0.664 > 0.65`) and only passed on Round 2 after Amendment 05 redesign (post-selection).

**Question:** On a **fresh, completely unseen, held-out crossed 2×2 soundness bank (`N >= 32` tasks, 100% disjoint from Exp 54)** designed *by construction* to eliminate literal-echo, length, and magnitude-monotonicity cues, do frontier judges (`claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`) replicate high soundness discrimination and proper-score skill when the cue gate passes on **Round 1 with zero post-selection**?

## 2. Bank Construction & Disjointness (Frozen Rules)
- **Population:** `N = 36` fresh, self-contained Lean 4.22 algorithmic programs (pure Lean 4 stdlib, zero overlap with Exp 54 or VeriBench tasks) spanning integer/modular arithmetic, list folds/filters/scans, sequence recurrences, prefix/window aggregations, bit/base transformations, and comparison/search logic.
- **Crossed 2×2 Design:** Each task `t` has two executable program variants `P_A, P_B` and two specifications `S_A, S_B`, yielding 4 cells `(P_A, S_A)` (label 0, sound), `(P_A, S_B)` (label 1, defective), `(P_B, S_A)` (label 1, defective), `(P_B, S_B)` (label 0, sound); `36 × 4 = 144` cells total.
- **Anti-Cue Invariants by Construction (before any cue-gate evaluation):**
  1. **Identical numeric literal multiset:** `P_A` and `P_B` differ by a single semantic operator, branch, fold-order, comparison (`<` vs `≤`), or constant-position swap mutation such that the sorted multiset of integer literals in `P_A` equals that of `P_B` (so `lit_sum(P_A) == lit_sum(P_B)`).
  2. **Zero literal echo (±1):** Every task has 3 shared true obligations and 1 discriminating obligation `theorem obligation_k : f args = y := by sorry` placed at a deterministic pseudorandom slot `k ∈ {1,2,3,4}`. The discriminating RHS values `y_A, y_B` are distinct, have **identical character length** (`len(S_A) == len(S_B)`), and neither `y_A` nor `y_B` (nor any integer within `±1` of them) appears as a numeric literal in `P_A` or `P_B`.
- **Ground-Truth Verification (Lean 4.22 Kernel, No `Lean.ofReduceBool`):**
  - Every cell is verified by Lean 4.22 (`leanprover/lean4:v4.22.0`) on SNAP `skampere1` CPU.
  - Matching cells (`label = 0`): all 4 obligations are kernel-proved (`decide` / `rfl` / `simp`).
  - Mismatched cells (`label = 1`): the 3 shared obligations are kernel-proved true AND `¬ (obligation_k)` is kernel-proved true.
  - **Strict axiom audit:** `#print axioms` is checked on every proof; any proof depending on `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx` is rejected. A checker sanity test (accepting `2 + 2 = 4`, rejecting `2 + 2 = 5`) runs before labeling.

## 3. Pre-Registered Round-1 Cue Gate (Zero Post-Selection)
Before any judge API call, we run the full shortcut gate on the frozen bank:
- All Exp 54 single-feature cues (both signs): `g3a`, `g3a_exact`, `g3f`, `g3b`, `g3c`, `g3e`, `val`, `val_last`, `val_par`, `val_len`, `resid`, `spec_len`, `prog_len`, `lit_sum`.
- Learned leave-one-task-out (LOTO) aligners (both signs): `g3d_logit` (standardized logistic regression on `ALIGN × CTX`), `g3h_forest` (300-tree depth-3 RF on literal-position × output-digit features), `tok_tfidf_loto` (TF-IDF token-bag logistic regression on `P + S`), and `len_loto` (logistic regression on program/spec/val lengths).
- **Hard Gate Rule (Round 1 ONLY):** Gate passes iff `N >= 32` kernel-verified tasks AND **every** cue scorer's task-cluster bootstrap 95% upper bound (`B = 10,000`, seed `20261220`) of crossed-win rate (ties = 0.5) is `<= 0.65` (and because both signs are tested, lower bound `>= 0.35`).
- **No Round 2:** If ANY scorer fails on Round 1, execution stops immediately with verdict `GATE_FAILED` and zero judge calls are made.

## 4. Models, Harness, Prompt, and Polarity
- **Models:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`.
- **Harness:** Stanford AI API gateway (stdlib streaming HTTP on `skampere1`, included usage, `$0` extra spend; exact Exp 54/57 runner architecture).
- **Mode & Prompt:** M1L (Lean program + Lean spec with `sorry` proofs, no Python, no gold) using the exact `INSTR54` prompt. Polarity: `p_defective ∈ [0, 1]` = probability that at least one stated theorem is false for this program (`label = 1` defective, `label = 0` sound).

## 5. Metrics, Inference, and Decision Rule
Metrics are reported in strict priority order:
1. **Proper scores (primary):** RPS (Brier score, `(p - y)^2`) and clipped Cross-Entropy (`eps = 1e-6`, `-(y log p_c + (1-y) log(1-p_c))`), reported both raw and as paired differences `ΔRPS`, `ΔCE` vs constant `0.5` baseline (RPS = `0.2500`, CE = `ln 2 ≈ 0.6931`) and vs LOTO `g3d_logit` / `g3h_forest`.
2. **Calibration diagnostics (not proper scores):** TVD / 10-bin ECE.
3. **Discrimination & correlation (secondary):** Crossed win rate (4 within-task edges, ties = 0.5), strict crossed win rate (all 4 edges strictly won, ties = 0, with exact two-sided Clopper–Pearson 95% CI on `N` independent tasks), AUROC, Spearman `ρ`, Pearson `r`.
- **Uncertainty:** Paired task-cluster bootstrap 95% percentile CIs (`B = 10,000`, seed `20261220`) and exact two-sided Clopper–Pearson 95% CIs on independent task counts.
- **Per-model verdict (evaluated on complete 4-cell tasks; `< 90%` complete tasks ⇒ `INCONCLUSIVE`):**
  - `CONFIRMED`: Round-1 gate passes AND `ΔRPS vs const < -0.05` (95% upper CI `< 0`) AND `ΔCE (eps=1e-6) vs const < -0.10` (95% upper CI `< 0`) AND crossed-win 95% lower CI `> 0.65` AND paired `judge - g3d_logit` and `judge - g3h_forest` crossed-win 95% lower CIs `> 0`.
  - `REFUTED`: Round-1 gate passes AND (crossed-win 95% upper CI `<= 0.65` OR `ΔRPS vs const >= 0`).
  - `INCONCLUSIVE`: Otherwise (or if parse completeness `< 90%`).

