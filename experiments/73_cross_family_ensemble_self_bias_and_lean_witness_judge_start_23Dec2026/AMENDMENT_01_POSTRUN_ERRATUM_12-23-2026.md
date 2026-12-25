# Experiment 73 — Post-run Erratum to Amendment 01 (12-23-2026)

## Preservation and reason for this notice

This notice preserves `PREREG.md` and `AMENDMENT_01.md` byte-for-byte rather than rewriting a frozen protocol.

| Frozen record | SHA-256 |
|---|---|
| `PREREG.md` | `1fae26dd20c5d0c7b7abad1b9075909ce3f3566a7f9aa4484db8011b01f144d2` |
| `AMENDMENT_01.md` | `1fdbf4182fdd8396cf05846ae45ff0a9792af169b1613359b3d7905255c9d8dc` |

The historical Part B certification in commits `df211d7a` and `d6cd2e4e` is **NO-GO**. Cross-cutting Gemini 4 Carbon High light QA found concurrent timeout-dependent outcomes, no per-witness Lean receipts, an insufficient typed certification boundary, and retention of `exp71_unsound_false` in the generated proof scope. Its prompt, raw stream and full review are preserved under [`paper_latex/mega_tech_report/qa/`](../../paper_latex/mega_tech_report/qa/). No second model review was run for this correction.

## Historical artifacts superseded only by new receipt-backed evidence

| Historical artifact | SHA-256 before this correction |
|---|---|
| `scripts/verify_and_analyze73.py` | `6d8786305b1c138cd9429ef028610ef531630e5b2b7d631256eefda42c5d0b11` |
| `results.md` | `29d0fc1634882322693053c2109cbe92d62e90769e905e40e0ab677e92391506` |
| `results/summary73.json` | `87b3e0c1e4237fbe02c75fb97a90e29faefef9ee533eef7c55319317d540cb9b` |
| Mega-report fragment `73_cross_family_ensemble_and_lean_witness_judge.tex` | `2bd445d01d7ac6f8c36727176806bbf24ffd89bc96c2a8e2e1a4d4a3666a0274` |
| `results/partA_ensemble73.json` before CE inferential fields were added | `efe7b3b591dc9accf61f341f8f01a855f1f905405d3365efdd3ad76a6ed6d4de` |

The old `15/16`, `11/16`, `14/16` Exp 70 and `2/16`, `1/16`, `1/16` Exp 71 recall counts must not be cited as Lean-certified. Non-Lean response validity, probabilistic metrics, paired effects and exact tests remain subject to independent comparison against the historical summary.

## Deterministic correction procedure

1. Make zero new LLM calls and preserve all three `preds73_*.jsonl` inputs and their hashes.
2. Require `192/192` valid responses, `96` eligible flagged rows and `96` sound rows; deduplicate to `33` `(source_exp, source_id, sanitized_witness)` checks and map every shared outcome back by `(model, req_id)`.
3. Run sequentially with Exp 70 timeout `60s` and Exp 71 timeout `180s`. Distinguish `verified`, `compile_rejected`, `sanitized_rejected`, `timeout_unresolved`, `axiom_rejected`, `receipt_invalid` and `source_rejected`; a timeout remains unresolved.
4. Parse exactly one typed data literal per flat binder. Support quoted strings/chars with validated escapes, lists, records and parenthesized negative integers; reject commands, tactics, arbitrary identifiers, unsupported escapes, unparenthesized negatives and arity mismatches before Lean.
5. For Exp 71, emit only the pre-marker proof prefix and selected target `Post_prop` definition. Exclude `exp71_unsound_false`, `exp71_equiv`, `exp71_incomplete_implies` and suffix `#print` commands while retaining the gold correctness theorem and its dependencies. Reuse the frozen proof's projection expression and core precondition forms in one Lean invocation.
6. Require trusted controls before model-witness certification: 32 positive differentials, 32 sound negatives, two Pre-negatives and 13 parser controls. Exp 70 controls derive only from frozen bank cells; Exp 71 controls derive only from frozen `exp71_unsound_false` proofs. No prediction row selects a control.
7. Persist each completed check immediately to `results/witness_verification_receipts73.jsonl`, then assemble full sources, snippets, hashes, outputs, axioms and timings in `results/witness_verification_receipts73.json`.
8. Independently reconstruct and replay every distinct emitted source with `scripts/validate_receipts73.py`; recheck source hashes, allowed axioms `{propext, Classical.choice, Quot.sound}`, all request mappings, exact tests, Holm adjustments, bootstrap intervals and historical non-Lean fields.
9. Expand Part A reporting with clipped CE sign-flip tests and within-suite Holm `m=3`/`m=6`, plus the existing post-hoc RPS/CE intervals. The `m=6` family is two ensembles times three models within one suite, not across five suites. Do not invent a median-match margin or across-suite rule.

## New outcome

**PENDING — no new Part B certification is claimed yet.** The new artifact hashes, per-model outcomes, unresolved counts, control outcomes and independent replay verdict will be recorded here only after the deterministic run and validation complete. Experiment 74 is a separate owner's follow-up and is not evidence for this correction.

## Reconciliation addendum (12-25-2026)

The prescribed Experiment 73 run was deliberately stopped after controls when Experiment 76 landed. **No new Experiment 73 Part B certification is claimed.** The stopped JSON and JSONL are controls-only partial artifacts, not final receipts; their SHA-256 values are `b62f0cf9051ca3a1ff17aca1be6df69cd9bba0fc2af1daaaafc4a6d543a41b57` and `1b94af8f1dee6a4cadc20ffbce9c6472ef2d5f69660c65cd8f6b53254aad71b1`. They are excluded from public Git and preserved privately.

A separate trusted-control gate subsequently passed `66/66` Lean controls (32 positive `verified`, 32 negative `compile_rejected`, and two Pre-negative `compile_rejected`) and `13/13` parser controls; static typed parsing accepted `33/33` unique frozen witnesses. These controls are not a `192/192` model-witness certification.

The final witness evidence is [Experiment 76's clean-scope sequential record](../76_sequential_clean_scope_witness_cert_and_16task_redundancy_audit_start_23Dec2026/results.md): `192/192` new receipts, `0/32` certified false alarms per model, and `15/16` Experiment 71 recall on every model with one shared `120.091s` timeout represented by three cached receipts. Experiment 74 is the initial replay and is superseded by Experiment 76. The Experiment 73 verifier scripts are retained only as the correction implementation and control evidence, not as final model-witness receipts.
