# Experiment 76 — Pre-Registration: Clean-Scope Sequential Deduplicated Lean 4.22 + Mathlib Witness Certification & Complete 16-Task Exp 71 Semantic Non-Redundancy Audit

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/76_sequential_clean_scope_witness_cert_and_16task_redundancy_audit_start_23Dec2026/`
- **Spend & Compute:** `$0.00` (`0` new LLM calls; 100% deterministic local Lean `4.22.0` + Mathlib and CPU Python).

## 1. Scientific Motivation (Closing the Last Two Deterministic Technical Caveats)
1. **Part A — Clean-Scope Sequential Deduplicated Lean 4.22 + Mathlib Witness Certification:**
   - In Experiment 74, concurrent compilation (`max_workers=2`, `60s` timeout) caused `6/16` Astra and `15/16` Gemini timeouts on `exp71` despite all three models emitting `16/16` byte-identical valid counterexamples, and `theorem exp71_unsound_false` remained in the base file scope.
   - Here we strip `theorem exp71_unsound_false` (and `#print axioms`) cleanly from the base file scope BEFORE appending `exp76_witness_disproof`, run sequentially (`max_workers=1`, `timeout=120s`), deduplicate identical `(source_exp, task_id, variant, witness_lean)` checks while persisting ALL `192/192` full per-model receipts to `results/witness_receipts76.jsonl`, and execute a trusted control suite (`16/16` valid witnesses pass, `16/16` sound controls reject, `5/5` adversarial malicious witness injections rejected by the allowlist).
2. **Part B — Complete 16-Task Semantic Non-Redundancy Audit of Exp 71 `subtle_incomplete` + Sensitivity Re-Scoring:**
   - Experiment 71's `qa/label_redundancy_examples_12-23-2026.json` proved in Lean 4.22 that `2/16` `subtle_incomplete` omissions (`easy_set__11_myfirstchar`, `security_set__security_6858__safe__102_unsafebarekeybaselookup_safe`) are semantically redundant for uninterpreted functions, leaving the full 16-task audit pending.
   - Here we audit ALL `16/16` Exp 71 tasks systematically and re-score Exp 71 (`H71a`, `H71c`) and Exp 75 (`H75b`: `M2 - M1_equiv_instructed`) on the strictly non-redundant task subset (`exact 2^k` paired task sign-flip + Holm `m = 3`) to verify whether every headline verdict survives excluding all semantically redundant tasks.

## 2. Pre-Registered Checks
- **Part A:** `0/32` (`[0.000, 0.109]`) certified FA on `3/3` models, `0` timeouts across all `192/192` receipts, `16/16` (`100.0%`) verified Mathlib VB256 recall on `3/3` models, and `100%` pass on all trusted positive/negative/adversarial controls.
- **Part B:** Complete 16-task classification (`semantically_redundant` vs `non_redundant_audited`) persisted in `results/redundancy_audit76.json`, plus sensitivity re-scoring of `H71a`, `H71c`, and `H75b` excluding every redundant task.
