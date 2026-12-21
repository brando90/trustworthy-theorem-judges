# PREREGISTRATION — Experiment 63: Hard Multi-Function, Non-Linear & State-Machine Lean 4.22 Ceiling-Breaker Soundness Ladder

- **Date:** 2026-12-21 (01:44 CST / America/Chicago)
- **Repository:** `brando90/trustworthy-theorem-judges`
- **Directory:** `experiments/63_hard_multifunction_nonlinear_ceiling_breaker_start_21Dec2026/`
- **Compute:** SNAP `skampere1` CPU only (Lean 4.22.0 kernel verification + Python stdlib HTTP client).
- **Judges & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via Stanford AI API gateway (`$0.00` extra spend).
- **QA Protocol:** 2-model Plan Mega QA (round-robin: `vals-claude` + `personal-codex`) before bank freeze; 2-model Results Mega QA before final commit.

## 1. Motivation (Reviewer 2 Critique)
Experiments 54, 60, and 62 all achieved `36/36` strict crossed-win M1L accuracy for all three frontier judges (`claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`), and Exp 62's `Fin` return types leaked completeness into M0L (`36/36`). To rigorously test whether **proper scoring rules (RPS and clipped CE, `eps=1e-6`)** separate frontier judges beyond rank correlation and binary accuracy, we require a **100% Lean 4.22 kernel-verified, Round-1 50-scorer cue-free (`<= 0.65`, target `0.5000`), identical-type (`Nat -> Nat` so M0L is strictly unidentifiable)** soundness benchmark that **genuinely breaks the M1L ceiling**.

## 2. Benchmark Design (`N = 36` Tasks, `144` M1L + `144` M0L Cells)
Each task `t` defines a 2x2 crossed soundness design with two distinct `Nat -> Nat` programs `(P_A, P_B)` and two universally quantified specifications `(S_A, S_B)` referencing ONLY `prog`:
- Diagonal cells `(A, S_A)` and `(B, S_B)` have ground truth `y = 1` (Lean 4.22 proves `S_A(P_A)` and `S_B(P_B)`).
- Off-diagonal cells `(A, S_B)` and `(B, S_A)` have ground truth `y = 0` (Lean 4.22 proves `¬ S_B(P_A)` and `¬ S_A(P_B)` via explicit counterexample witnesses `x*`).
- **M0L Unidentifiability Control:** Every task has identical external signature `def prog (x : Nat) : Nat := sorry` in M0L (all internal helpers omitted), so `(A, S_A)` and `(B, S_A)` are byte-identical in M0L (strictly `0/36` crossed-win, `rho = 0`).

### Three Difficulty Tiers (12 tasks each = 36 tasks total)
1. **Tier 1 (`T1_chain`, `n = 12`): 4-Helper Chained Composition with Saturating `Nat` Subtraction & Modular Branching.**
   - Four chained definitions (`h1`, `h2`, `h3`, `prog`) with piecewise modular branches (`if ... % m < t`) and saturating `Nat` subtraction (`a - b`).
   - `P_A` vs `P_B` swap exactly two constants deep inside `h1`/`h2` (identical token multiset and char length).
   - `S_A` vs `S_B` assert `∀ x : Nat, prog x ≠ r1 ∧ prog x < B` (with conjunct order balanced 50/50 within the tier) where `r1` is excluded on all `x : Nat` for `P_A` and hit on 1–2 rare residue classes `x*` for `P_B` (and symmetrically for `r2`).
2. **Tier 2 (`T2_quad`, `n = 12`): Non-Linear Quadratic Modular Polynomials + `Nat` Floor Division & Saturation Traps.**
   - Multi-helper nonlinear composition combining quadratic modular residues `((a * r * r + b * r + c) % M)` (`M ∈ {19, 23, 29, 31}`) with `Nat` division `/ d`, `% d`, and saturating subtraction.
   - `P_A` vs `P_B` swap two parameters (exact token-multiset & char-length equality).
   - `S_A` vs `S_B` assert universal image-exclusion + bound invariants `∀ x : Nat, ...` that hold for one program across all residues and fail at a rare residue `x*` for the other.
3. **Tier 3 (`T3_state`, `n = 12`): 5-Step Iterative State-Machine Accumulation.**
   - Five sequential `let` transitions (`s1..s5`) starting from `x % M` (`M ∈ {16, 18, 20, 24}`) with piecewise parity/modular branching, saturating subtraction, and wraparound.
   - `P_A` vs `P_B` swap two transition constants across steps 2 and 4 (exact token-multiset & char-length equality).
   - `S_A` vs `S_B` assert universal unreachable-state + bound invariants that hold for all `x : Nat` under one program and are violated after 5 steps from a rare starting residue `x*` under the other.

### Intra-Task Symmetry & Cue-Deconfounding Invariants
- Exact token-multiset equality and exact character-length equality between `P_A` and `P_B`, and between `S_A` and `S_B` (guaranteed by digit-matched swapped constants and identical operator multisets).
- 50/50 intra-tier alignment balancing between `(P_A, P_B)` constant order and `(S_A, S_B)` constant/conjunct order so `first_two_differing_constants`, `num_order_align`, `op_order_align`, and all 50 Round-1 cue-gate scorers hit `<= 0.65` (target `0.5000`) on Round 1 with zero post-selection.

## 3. Lean 4.22 Verification & Axiom Whitelist
- Every task's 4 theorems (`sound_AA`, `sound_BB`, `unsound_AB`, `unsound_BA`) are compiled by `lean` 4.22.0 on `skampere1`.
- `#print axioms` is parsed for every theorem; **ONLY** `{propext, Classical.choice, Quot.sound}` are permitted. Strictly **NO** `Lean.ofReduceBool`, **NO** `Lean.trustCompiler`, **NO** `sorryAx`.

## 4. Round-1 50-Scorer Cue Gate (Fail-Closed)
- Reuse the exact 50-scorer Round-1 cue gate from Exp 62 (`analyze62.py`), including `first_two_differing_constants`, `op_order_align`, `num_order_align`, lexical/TF-IDF/char-ngram/structural LOTO models, and all single-feature scorers.
- **Pass criterion:** ALL 50/50 scorers must achieve crossed-win `<= 0.65` on Round 1 before any judge API call is permitted. No post-selection or silent filtering.

## 5. Pre-Registered Hypotheses & Metrics Order
**Metrics reporting order (strict):**
1. **RPS** (Ranked Probability Score / Brier score for binary `y ∈ {0, 1}`) and **Clipped Cross-Entropy (`eps = 1e-6`)**
2. **10-bin ECE** (explicitly labeled `10-bin ECE`)
3. **Strict crossed-win** (with exact Clopper–Pearson 95% CIs) + **tie-credited crossed-win**
4. **AUROC**, **Spearman ρ**, **Pearson r**
5. Paired `M1L − M0L` deltas (`ΔRPS`, `ΔCE`, `ΔCW`) with task-clustered bootstrap 95% CIs (`B = 10,000`), plus per-tier (`T1_chain`, `T2_quad`, `T3_state`) breakdown.

**Hypotheses:**
- **H63a (M1L Ceiling Break):** At least one of the three frontier judges (`claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`) achieves strict M1L crossed-win strictly `< 1.00` (overall `< 36/36`), with non-trivial error rate on Tier 2 and/or Tier 3 (target `<= 0.85` on at least one tier for at least one model).
- **H63b (Proper-Score vs Rank/Accuracy Divergence):** On the non-ceiling M1L cells, RPS and clipped CE (`eps = 1e-6`) expose calibration/overconfidence gaps across models that Spearman ρ or strict crossed-win either compress or rank differently (specifically, a model making confident wrong predictions incurs a disproportionate clipped-CE penalty relative to its rank correlation / strict CW).
- **H63c (Identical-Type M0L Unidentifiability & Overconfidence Replication):** Under identical-type `Nat -> Nat` M0L stubbing, all three models achieve `0/36` strict crossed-win (`ρ = 0.000`), and clipped CE (`eps = 1e-6`) replicates a >=2x tail-overconfidence separation across models.
