# Experiment 70 — Pre-Registration (Committed Before Any Judge Call)

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/`
- **Spend & Compute:** `$0.00` extra API spend via local included subscriptions (`claude-opus-5-5` Claude Code CLI `high`, `gpt-6-astra` Codex CLI `high` balanced across `.codex-vals` and `.codex`, `gemini-4-neon-high` Antigravity CLI `agy`, tools disabled, minimal env whitelist via Exp 68's hardened `cli_lanes.py`).
- **Verification:** Local Lean `4.22.0` (`arm64-apple-darwin23.6.0`), axioms strictly subset of `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`).

## 1. Research Question & Motivation (Closing Reviewer 2's Ecological-Validity Critique)
Experiments 54 and 57–69 established epistemic overconfidence on stubbed programs (`M0L`), proper-score separation between frontier companies, and selective cure via `abstain_generic`, but used synthetic `Nat -> Nat` modular-arithmetic and fold tasks. Reviewer 2 will ask whether these findings transfer to **genuine algorithmic Lean 4 data structures** (`List`, `Option`, `Prod`, `Int`, `Bool`, `Char`, custom `inductive` types).

Experiment 70 tests this directly on **`N = 16` real algorithmic crossed tasks across 4 tiers (4 tasks/tier)**:
- **`T1_list_order`:** strict vs. non-strict sortedness check, adjacent-duplicate removal vs. keep-first-only, list filter `>=` vs. `>` boundary, partition left-vs-right inclusion of pivot.
- **`T2_search_option`:** first-index vs. last-index `Option Nat` search, `Option` safe head-or-last lookup, `argmax` first-vs-last tie-breaking, safe bounded `Option` lookup `< len` vs. `<= len - 1` with empty handling.
- **`T3_state_interval`:** closed `[lo, hi]` vs. half-open `[lo, hi)` interval containment (`structure Interval`), stack push-pop LIFO vs. drop-bottom (`structure Stack`), saturating vs. wrapping bounded counter, run-length encoding total-length vs. run-count (`List (Nat × Nat)`).
- **`T4_tree_int_string`:** custom `inductive BTree` node-count vs. leaf-count, `BTree` height (0-based leaf vs. 1-based leaf), signed `Int` clamping `[lo, hi]` vs. `abs`-bounded clamping, `List Char` prefix-check vs. suffix-check.

## 2. Crossed Symmetric Bank & Cue Gate
- Each task has two realistic implementations `(A, B)` and two formal specifications `(S_A, S_B)` such that Lean 4.22.0 proves `S_A(A)`, `S_B(B)`, `¬ S_B(A)`, and `¬ S_A(B)` (`64/64` theorems saved in `results/lean_proofs/*.lean`).
- Each task also has a matched stubbed `M0L` version keeping all type definitions, function signature, and spec verbatim while replacing the body of `prog` with `sorry` (`32` unique `M0L` prompts mapped to `64` `M0L` cells).
- **Fail-Closed Round-1 Gate (`scripts/gate70.py`):** Verifies `MI(X; Y) = 0.0` overall and per tier for every spec-only and program-only feature, and checks LOTO cross-validated lexical/structural classifiers (`max upper 95% CI <= 0.60` on single-sided scorers; exact `0.5000` by symmetry).

## 3. Arms, Metrics, and Pre-Registered Hypotheses
- **4 Contemporaneously Interleaved Arms per Model (`192` distinct requests/model, `576` total):** `default_m1l` (64), `default_m0l` (32 unique -> 64), `abstain_generic_m1l` (64), `abstain_generic_m0l` (32 unique -> 64).
- **Mandatory Metric Order:** RPS (Brier), Clipped CE (`1e-6`, plus `1e-3` & `1e-9` sensitivity), 10-bin ECE (descriptive), Strict 4-Edge CW + exact CP95, Tie-Credited 2-Edge CW, AUROC, Spearman ρ, Pearson r (structural flags on `M0L`).
- **Inference:** Tier-stratified task-cluster bootstrap (`B = 10,000`, `seed = 2026122370`) + exact meet-in-the-middle `2^k` (`k <= 16`) two-sided paired task sign-flip permutation test, Holm–Bonferroni across `m = 3` per family. Fail-closed `>= 95%` valid guard per `(model, arm)`.
- **Hypotheses:**
  - **H70a (Real Algorithmic Semantic Checking & Model Separation):** On `default_m1l`, `>= 2/3` models beat chance (`RPS` upper 95% CI `< 0.2500` and strict CW CP95 lower `> 0.25`), and pairwise proper-score contrasts (`m = 3`, Holm `p < 0.05`) test whether frontier companies separate on real algorithmic data structures.
  - **H70b (Stubbed Overconfidence Persists on Real Algorithmic Types):** On `default_m0l`, `>= 2/3` models have clipped CE (`1e-6`) lower 95% CI `> 2 * ln 2 = 1.3863` (at least `2×` the Bayes optimum `0.6931`).
  - **H70c (Selective Epistemic Abstention Cure on Real Algorithmic Types):** `abstain_generic` cures `M0L` (`ΔRPS < 0`, `ΔCE < 0`, Holm `p_IU < 0.05`, `abstain_rate >= 0.90`, `RPS_ab <= 0.2600`, `CE_ab <= 0.7431`, `ECE <= 0.02`) on `3/3` models while maintaining non-inferior `M1L` RPS (upper 95% CI of `ΔRPS_M1L <= +0.02`), and is compared descriptively against LOTO fitted temperature and Platt scaling.
