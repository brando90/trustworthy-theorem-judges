# Experiment 85 Amendment 01 — Resolution of `agy` Plan QA (`GO-WITH-FIXES` -> `GO`, Before Any LLM Calls)

- **Date:** 12-25-2026 (committed BEFORE any LLM calls).
- **Source:** `qa/plan_qa_agy.txt` (`gemini-4-carbon-high` 1-pass Light Plan QA).

## Resolved Findings
1. **Upgraded Channel 2 verifier tactic & Python-oracle Lean assertion (`scripts/verify_reffree85.py`):** Added helper-definition unfolding (`lean_helpers`), structural bridge lemmas (`_hfold`, `_hbt`) so natural `{fn_name}`-delegating `f_bug_body` witnesses discharge cleanly across `prefix_last` and all `5/5` `btree_alg` tasks, and explicit `theorem exp85_py_oracle_eq : {fn} {witness_pat} = {py_out_lean} := by decide` asserting Lean–Python agreement on the witness input.
2. **Hardened JSON parser & prompt guidance (`scripts/run_exp85.py`):** Filtered extracted JSON candidates by required schema keys (`"p_valid"`/`"p_sound"` or `"verdict"`); explicitly instructed models not to use `let`, `:=`, `;`, `sorry`, or newlines in `f_bug_body`.
3. **Exact sign-flip test, dynamic MTR header, & recall CIs (`scripts/analyze85.py`):** Replaced Monte Carlo sign-flip on sparse nonzero task differences (`k <= 16`) with exact `2^k` enumeration; replaced hardcoded `0/30` (`0/90`) Mega Tech Report headline string with dynamic pooled counts and CP95 intervals; added task-cluster bootstrap 95% CIs on `cert_total_recall`.
