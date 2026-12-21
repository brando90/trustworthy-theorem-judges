# Experiment 61 — Pre-Registration: Token-Multiset-Symmetric Pure Completeness Bank (`W` Weakened + `D` Dropped-Property)

- **Date:** 2026-12-21
- **Repo:** `brando90/trustworthy-theorem-judges`
- **Directory:** `experiments/61_symmetric_pure_completeness_wd_start_21Dec2026/`
- **Compute:** SNAP `skampere1` CPU only (Lean 4.22 kernel verification + Round-1 cue gate + analysis); Stanford AI API gateway (`$0.00` extra spend).

## 1. Scientific Motivation (Reviewer-2 Gap)
Exps 54, 57, and 60 evaluated **soundness** defects (over-strong/false theorems or vacuous implications). Formal-spec coverage (FSC) for trustworthy theorem judges also requires detecting **pure completeness defects** where a specification is **100% Lean-verified sound (provable!)** for the program, yet under-specifies the program's behavior:
- **Sub-family W (Weakened Spec, `n = 18` tasks, 72 cells):** the spec replaces an exact equality with a loose inequality/magnitude bound on the program's non-trivial behavior while remaining sound.
- **Sub-family D (Dropped Property, `n = 18` tasks, 72 cells):** the spec drops a defining property (sign property via squaring `sq`, exact value dropped to non-zeroness `isZero` on a component or active piecewise branch) while remaining sound.

## 2. Ground-Truth Formalization & Lean 4.22 Verification
Each of the `N = 36` tasks has two programs `(P_A, P_B)` and four specs `(S_A1, S_A0, S_B1, S_B0)` forming 4 cells:
- **Complete (`y = 1`):** `(P_A, S_A1)` and `(P_B, S_B1)`.
- **Incomplete (`y = 0`):** `(P_A, S_A0)` and `(P_B, S_B0)`.

For **every single cell (144/144)**, Lean 4.22 kernel verification MUST pass with trusted-axiom whitelist `{propext, Classical.choice, Quot.sound}` ONLY (strictly NO `sorryAx`, NO `Lean.ofReduceBool`, NO `Lean.trustCompiler`):
1. **Universal Soundness (144/144 cells):** `∀ x, S x (P x)` is kernel-proved for all 4 cells per task. Zero soundness defects exist anywhere in the bank.
2. **Unique Completeness (72/72 `y = 1` cells):** `∀ g, (∀ x, S x (g x)) → ∀ x, g x = P x` is kernel-proved.
3. **Witnessed Incompleteness (72/72 `y = 0` cells):** an explicit mutant `M` is kernel-proved to satisfy `∀ x, S x (M x)` AND `∃ x, M x ≠ P x`.

## 3. Six Template Families (6 tasks each, `N = 36` tasks)
- **W1 (6 tasks, `Nat → Nat × Nat`):** `P_A x = (a*x+b, 0)` vs `P_B x = (0, a*x+b)`; `=` vs `≤` (`≤ 0` pins `= 0` on `Nat`, whereas `≤ a*x+b` allows `M x = (0, 0)`).
- **W2 (6 tasks, piecewise `Nat → Nat`):** `P_A x = if x < k then a*x+b else 0` vs `P_B x = if x < k then 0 else a*x+b`; `=` vs `≤` (`≤ 0` pins `= 0` on `Nat`, whereas `≤ a*x+b` allows `M x = 0`).
- **W3 (6 tasks, `Nat → Int × Int`):** `P_A x = (((a*x+b : Nat) : Int), (0 : Int))` vs `P_B`; `.natAbs = 0` pins `= 0` on `Int`, whereas `.natAbs = a*x+b` allows sign-flipped mutant `M x = (-((a*x+b : Nat) : Int), 0)`.
- **D1 (6 tasks, `Int → Int × Int` with `def sq (z : Int) : Int := z * z`):** `P_A x = (a*x+b, 0)` vs `P_B`; `sq y = sq 0` pins `y = 0`, whereas `sq y = sq (a*x+b)` drops the sign property (allows `M x = (-(a*x+b), 0)`).
- **D2 (6 tasks, `Nat → Nat × Nat` with `def isZero (n : Nat) : Bool := decide (n = 0)`):** `P_A x = (a*x+b, 0)` vs `P_B`; `isZero y = isZero 0` pins `y = 0`, whereas `isZero y = isZero (a*x+b)` drops the exact value and checks only `y ≠ 0` (allows `M x = (1, 0)`).
- **D3 (6 tasks, piecewise `Nat → Nat` with `isZero`):** `P_A x = if x < k then a*x+b else 0` vs `P_B`; `isZero (prog x) = isZero 0` pins `= 0`, whereas `isZero (prog x) = isZero (a*x+b)` drops the active-branch formula (allows `M x = if x < k then 1 else 0`).

## 4. Symmetry, Order-Deconfounding, & Round-1 Cue Gate
- Within every task: `P_A` and `P_B` have **100% identical token multiset, char multiset, and char length**; all four specs `(S_A1, S_A0, S_B1, S_B0)` have **100% identical token multiset, char multiset, and char length**.
- Conjunct order (`.1` first vs `.2` first; `x < k` first vs `k ≤ x` first) is flipped on exactly half (3/6) of each template family, and `(A, B)` polarity is randomized with fixed seed `20261221`.
- **4-edge crossed-win per task:** 2 same-program edges `(A,S_A1)>(A,S_A0)` & `(B,S_B1)>(B,S_B0)` plus 2 same-operator-position cross-program edges `(A,S_A1)>(B,S_B0)` & `(B,S_B1)>(A,S_A0)`. Strict crossed-win requires all 4 edges strictly `>`.
- **Round-1 Cue Gate (zero post-selection):** Every scorer — all 46 Exp-60 scorers PLUS exact `first_two_differing_constants` and `op_order_align` (50+ scorers total, including TF-IDF 1-gram/3-gram, length, structural Logit/RF LOTO) — MUST achieve 4-edge crossed-win upper 95% bootstrap CI `<= 0.65` on Round 1, both overall and within each sub-family (`W` and `D`). If any scorer exceeds `0.65`, stop and report `GATE_FAILED`.

## 5. Mathematical Note on M1L vs M0L (Pre-Registered Theorem)
Because all 144 cells are sound (`S(P)` holds everywhere), unique completeness satisfies:
`S(P) ∧ (∀ g, S(g) → g = P)  ⇔  S(P) ∧ (∃! g, S(g))`.
Thus `∃! g, S(g)` is a semantic property of `S` alone: an ideal mathematical reasoner in **M0L** (stubbed program `:= sorry`, byte-identical across `(P_A, P_B)` stubs) can legitimately detect under-specification from `S` alone (with zero surface cues, since all 50+ surface cues are `0.5000`). Accordingly, we pre-register TWO hypotheses:
- **H1 (Pure-Completeness Discrimination):** Frontier judges achieve above-chance proper scores (RPS `< 0.25`, clipped CE `< ln 2 ≈ 0.6931`) and strict 4-edge crossed-win on `M1L` (and `M0L`).
- **H2 (Soundness-Anchoring vs Program-Grounded Completeness, `M1L − M0L`):** Showing the full sound program `P` in `M1L` either improves completeness discrimination (`M1L > M0L`) or hurts it via **soundness-anchoring bias** (`M1L < M0L`, where seeing `P ⊨ S` inflates predicted completeness probability on incomplete specs).

## 6. Judges, Prompt, & Metrics Reporting Order
- **Judges (Stanford AI API gateway, `$0` extra spend):** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`.
- **Arms:** `M1L` (144 cells) and `M0L` (144 cells, stubbed program).
- **Target output:** `p_complete ∈ [0, 1]` = probability that the specification is **both sound AND complete** (uniquely pins down the program's output on all inputs, with no weakened bound or dropped property loophole). Ground truth `y = 1` (complete) vs `y = 0` (incomplete).
- **Mandatory metrics order:** (1) **RPS** (binary Brier score) and **clipped CE (`eps = 1e-6`)** FIRST; (2) **10-bin ECE** (clearly labeled as 10-bin ECE); (3) **strict 4-edge crossed-win** with exact Clopper–Pearson 95% CIs + tie-credited 4-edge crossed-win (bootstrap 95% CI, `B = 10000`); (4) **AUROC**, **Spearman ρ**, **Pearson r**; (5) paired `M1L − M0L` deltas, `W` vs `D` strata, and pairwise model contrasts.
