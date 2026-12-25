# Experiment 79 Amendment 01 — Resolution of `agy` Plan QA (`NO-GO` -> `GO`, Before Any LLM Calls)

- **Date:** 12-25-2026 (before any LLM judge call in Experiment 79).
- **Source:** `qa/plan_qa_agy.txt` (`gemini-4-carbon-high` 1-pass Light Plan QA).

## Resolved Blocking Findings
1. **Runner `cli_lanes.py` API & timeout fixes (`scripts/run_exp79.py`):** Replaced the broken `call_single_attempt` call/dict-unpacking with the validated `run_m1_equiv75.py` pattern: `raw, meta = call_single_attempt(model, req["prompt"], att, timeout=timeout)`, explicit `tool_used`/`timeout`/`rc`/`is_error`/`pin_ok` status checks, JSON boolean rejection guard before float coercion on `parse_p_sound(raw)`, and default `--timeout 360`.
2. **Eliminated gold-free rewrite cues & proved 100% `Post_gold` completeness (`scripts/build_bank79.py`, `scripts/cue_gate79.py`):**
   - Removed all `≥`, `>`, and `const = fn(...)` rewrite-only markers (`max_abs_op_deltas["ge"] = 0`, `["gt"] = 0`, `["rev_fn_eq"] = 0`, `["neg"] = 0`, `["imp"] = 0`, `["iff"] = 0`).
   - Upgraded all `24/24` tasks to `100%` unique specification completeness for `fn_def`/`source.py`, adding Lean-4.22-proved `exp79_gold_unique` and `exp79_gold_implies_weak` (`24 × 7 = 168/168` kernel-verified theorems with axioms `⊆ {propext, Classical.choice, Quot.sound}`, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
   - Added `{disj, le, lt, ge, gt, rev_fn_eq}` to `cue_gate79.py` and persisted per-task `task_rps` and `p_oof`: gold-free Outer-LOTO is now pure chance (`logreg` RPS `0.2244`, AUROC `0.4948`; `rf` RPS `0.2156`, AUROC `0.5951`), while with-gold `outer_loto_full_lexical_rf` (`RPS 0.1219`, `AUROC 0.8984`) is retained as the strict paired per-task hard comparator in `H79a`.
3. **Analyzer & Terminology fixes (`scripts/analyze79.py`):** Clarified `"Outer-LOTO"` (fixed `C = 1.0` / `max_depth = 3`), enforced `model` and `prompt_sha256` verification in `load_preds`, paired `H79a` on per-task `rf_task_rps`, enforced directional sign checks, and added both the `H79c` detection-rate sign-flip test and joint `m = 6` Holm p-values.
