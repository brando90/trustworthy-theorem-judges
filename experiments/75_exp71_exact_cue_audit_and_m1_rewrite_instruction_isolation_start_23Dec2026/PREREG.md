# Experiment 75 — Pre-Registration: Full Lexical Cue Audit, Incomplete-Obligation Distinctness Check, and Pure Gold-Specification Isolation (`M1_equiv_instructed`)

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/75_exp71_exact_cue_audit_and_m1_rewrite_instruction_isolation_start_23Dec2026/`
- **Spend & Compute:** `$0.00` extra API spend via local included subscriptions (`claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high` via `agy`).

## 1. Scientific Motivation (Closing Every Remaining Exp 71 Caveat)
1. **Part A — Complete Lexical Cue Suite & Incomplete-Obligation Audit (`0` LLM calls):**
   - Experiment 71's `gate71.py` implemented only `SequenceMatcher` ratio similarity. Here we compute the complete lexical cue suite on Exp 71's 48 specifications: exact normalized **Levenshtein similarity**, `SequenceMatcher`, **token-Jaccard**, **negation-token (`¬`/`Not`) count**, **conjunct (`∧`) count**, and **character/token-length delta** (both directional and bidirectional AUROC), plus LOTO logistic regression and random-forest RPS baselines.
   - We test **H75a**: whether Exp 71 `M2` beats the strongest gold-referenced lexical cue baseline (exact $2^{16}$ paired task sign-flip test, Holm `m = 3`).
   - We also audit all 16 `subtle_incomplete` variants to verify that every dropped conjunct is a distinct obligation (zero predicate duplication in surviving conjuncts, and Lean-4.22-verified `Post_prop → Post_prop_incomplete`).
2. **Part B — Pure `M1_equiv_instructed` Isolation Arm (`48` items × 3 models = `144` calls, `$0.00`):**
   - In Experiment 71, `M2` both supplied the gold specification and added the clause *"; harmless logical rewrites or conjunct reorderings are acceptable"*, which `M1` omitted.
   - Here we run `M1_equiv_instructed`: byte-identical to Exp 71 `M1` (reference-free, NO gold specification) with ONLY that exact equivalence clause added.
   - This cleanly decomposes Exp 71's `H71c` (`M2 - M1`) via exact $2^{16}$ paired task sign-flip tests (Holm `m = 3`):
     - **Pure equivalence-instruction effect (`M1_equiv_instructed - M1`):** tests whether simply allowing harmless rewrites eliminates the `11–15/16` reference-free false alarms.
     - **Pure unconfounded gold-specification value (`H75b`: `M2 - M1_equiv_instructed`):** isolates the exact gain from providing the human-written gold specification with zero prompt-wording confound.

## 2. Pre-Registered Hypotheses
- **H75a (M2 Beats Strongest Lexical Cue Baseline):** On `>= 2/3` models, Exp 71 `M2` strictly beats the strongest LOTO gold-referenced lexical cue baseline (exact $2^{16}$ paired task sign-flip, Holm `m = 3`, `p < 0.05`).
- **H75b (Pure Unconfounded Gold-Specification Value):** `M2 - M1_equiv_instructed` yields statistically significant paired RPS improvement (`< 0`, exact $2^{16}$ sign-flip, Holm `m = 3`, `p < 0.05`) on `>= 2/3` frontier models even after matching the equivalence instruction identically.
