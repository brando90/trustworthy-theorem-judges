# Experiment 81 Amendment 01 — Resolution of `agy` Plan QA (`GO-WITH-FIXES` -> `GO`, Before Any LLM Calls)

- **Date:** 12-25-2026 (committed BEFORE any LLM calls).
- **Source:** `qa/plan_qa_agy.txt` (`gemini-4-carbon-high` 1-pass Light Plan QA).

## Resolved Blocking & Major Findings
1. **Fixed `M1_equiv` `parse_p_sound` dict crash & `parse_witness_json` zero/list corruption (`scripts/run_exp81.py`, `scripts/verify_reffree81.py`):** Unpacked `parse_p_sound(raw)["p"]` properly; preserved scalar `0`/`False`, JSON lists, and comma-separated witness arguments in `parse_witness_json` and `parse_args_tokens`; added the identical `Precondition:` block to `prompt_m1_equiv` for exact Arm 1 / Arm 2 input parity.
2. **Fixed `rfc` ASCII precondition (`scripts/build_bank81.py`):** Set `pre_body = "c ≤ 127"` and `0..127` differential-oracle sampling on `rfc_set_real__my_email_quoted_pair_needed` and `rfc_set_real__my_json_ws_char` to match `source.py`'s `assert 0 <= c <= 127` with zero divergence.
3. **Added `{fn}` to Channel 2 `simp only` (`scripts/verify_reffree81.py`):** Enables Lean 4.22.0 to discharge point-patched `f_bug` witnesses calling `{fn}` (`40/40 = 100%` vs `4/40` before).
4. **Fixed `H81a` `3/3` zero-FA gate, `H81c` joint `m = 6` gate, SHA-256 receipt cache key, and cue disclosure (`scripts/analyze81.py`):** Enforced `all_zero_fa` across `3/3` models for `H81a` and joint `m = 6` Holm for `H81c`; keyed receipt cache by `payload_sha256`; replaced invalid one-sample sign-flip against `const_rps` with task-cluster bootstrap 95% CIs; explicitly disclosed `AUROC` (`0.6289` RF, `0.5548` LogReg on the frozen bank) on the 16-feature cue gate and noted residual `const + var` / literal `5` cues (which cannot manufacture Lean-verified constructive witnesses!).
