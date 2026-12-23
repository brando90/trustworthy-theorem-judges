# Experiment 71 — Pre-Registration: Real VeriBench VB256 Subtle Single-Obligation Defects with Mathlib Proofs & Edit-Distance-Matched Controls

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/`
- **Spend & Compute:** `$0.00` extra API spend via local included subscriptions (`claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high` via `agy`, tools disabled, minimal env whitelist via Exp 68's `cli_lanes.py`).
- **Verification:** Local Lean `4.22.0` + Mathlib (`lake env lean` in read-only Exp 09 packet project), axioms strictly subset of `{propext, Classical.choice, Quot.sound}` ONLY (zero `sorryAx`, zero `Lean.ofReduceBool`).

## 1. Scientific Motivation (Closing Exp 51's Edit-Similarity & Gross-Defect Critique and Exp 50/53's Subtle-Defect Gap)
Experiment 51 showed that gold edit similarity alone achieved `AUROC = 1.000` on vacuous, weakened, and dropped defect families (because those edits turned every assertion into `P ∨ True` or deleted all theorems), and only GPT-6 Astra completed the bank. Experiments 50 (Amendment 02) and 53 remained inconclusive or stopped at cue gates on subtle single-obligation defects.

Experiment 71 selects **`N = 16` diverse real kernel-clean VeriBench VB256 tasks across 7 domains** (`crypto_set_synthetic`, `finance_set_synthetic`, `gov_cert_set_real`, `rfc_set_synthetic`, `easy_set`, `humaneval_set`, `security_set`), keeping their **real Python source + natural-language docstrings** and **real Lean 4.22 + Mathlib specifications** (proof bodies stripped to `sorry` so judges assess specifications, not proofs). For each task, we construct **3 minimal surgical variants** on the real `Post_prop` conjunction:
1. **`gold_equiv_rewrite` (`y = 1`):** Semantically equivalent rewrite reordering conjuncts (and wrapping one conjunct in `True → ...`), **proved equivalent (`Post_gold ↔ Post_rewrite`) in Lean 4.22 + Mathlib** via pure core Lean 4 proof terms.
2. **`subtle_unsound` (`y = 0`):** Minimal 1-conjunct negation in `Post_prop` while keeping all other conjuncts intact, **proved false (`¬ ∀ args, Pre → Post_unsound`) in Lean 4.22 + Mathlib** directly against the real gold `correctness_thm`.
3. **`subtle_incomplete` (`y = 0`):** Single named-obligation deletion — drops ONE genuine non-trivial conjunct from `Post_prop` while keeping all remaining `k - 1 >= 1` real postconditions intact (never vacuous `True`, never deleting all theorems), **proved implied by gold (`Post_gold → Post_incomplete`) in Lean 4.22 + Mathlib**.

## 2. Mandatory Edit-Similarity & Surface Cue Gate (`scripts/gate71.py`)
Before any judge call, `gate71.py` computes normalized Levenshtein edit similarity to the gold specification (`gold_edit_sim`), length delta, and LOTO logistic AUROC, verifying that **gold edit similarity does NOT trivially separate `gold_equiv_rewrite` from `subtle_unsound` or `subtle_incomplete` (`AUROC < 0.85`)**, eliminating Exp 51's `AUROC = 1.000` edit-similarity artifact.

## 3. Arms, Metrics, and Pre-Registered Hypotheses
- **2 Contemporaneously Interleaved Modes (`16 × 3 × 2 = 96` distinct requests/model, `288` total):**
  - `M1` (**Reference-Free**): real Python source + docstring + candidate Lean 4 specification (no gold spec).
  - `M2` (**With-Gold**): real Python source + docstring + gold Lean 4 specification + candidate Lean 4 specification.
- **Metrics (Mandatory Order):** RPS (Brier), Clipped CE (`1e-6`, plus `1e-3` & `1e-9`), 10-bin ECE, AUROC, Spearman ρ, Pearson r, plus stratified detection rates (`p < 0.5`) for `subtle_unsound` vs `subtle_incomplete` and false-alarm rate (`p < 0.5`) on `gold_equiv_rewrite`.
- **Inference:** Task-clustered bootstrap (`B = 10,000`, `seed = 2026122371`), exact `2^k` (`k <= 16`) two-sided paired task sign-flip permutation test, Holm–Bonferroni across `m = 3` models per family; fail-closed `>= 95%` valid guard per `(model, mode)`.
- **Hypotheses:**
  - **H71a (`M2` beats constant & edit-similarity baseline):** With-gold `M2` beats both the constant base-rate forecast (`RPS = 2/9 = 0.2222`, Holm `p < 0.05`) and the gold-edit-similarity baseline on `>= 2/3` models.
  - **H71b (`M1` reference-free soundness vs completeness gap):** Measures whether reference-free `M1` catches `subtle_unsound` while under-detecting `subtle_incomplete` (paired task-level detection gap) and/or over-flagging `gold_equiv_rewrite`.
  - **H71c (Value of human-written gold spec `M2 - M1`):** Paired task-level `ΔRPS` and `ΔCE` quantifying the exact proper-score gain of providing the gold specification on real VB256 subtle defects.
