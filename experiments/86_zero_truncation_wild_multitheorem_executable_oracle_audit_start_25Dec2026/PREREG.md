# Experiment 86 Preregistration — Zero-Truncation Full-Signature Wild Multi-Theorem Audit + Isolated Executable Python Oracle (`N = 100` Wild Files, `N = 40` Stratified Slice)

**Date:** 12-25-2026 (frozen BEFORE any LLM call)
**Owner:** Antigravity session (strictly read-only on `experiments/09_...`; zero edits to `experiments/09, 70, 71, 82, 83, 84`)
**Budget:** `$0.00` extra API spend (local included frontier subscriptions only: `claude-opus-5-5`, `gemini-4-neon-high`, `gemini-4-carbon-high`)

## 1. Research Question & Motivation
Experiment 82 audited real wild agent-generated Lean files on a `32`-file slice, but suffered two engineering limitations: (i) middle-truncation at `14,000` characters hid `313/830 (37.7%)` of theorem statements across `29/32` files, and (ii) it never executed `source.py` or a buggy implementation `f_bug`—relying only on `ast.literal_eval` string checks and flagging proof-body `sorry` (`item034`) despite human Formal Specification Coverage (FSC) ignoring proofs.

**Decisive question:** When we eliminate theorem truncation completely (extracting **100% of all `2,709/2,709` declaration/theorem signatures** across all `100` wild files, `max <= 10,540` chars, `0` files truncated, stripping proof bodies so statement-only coverage matches the human FSC rubric) and pair three frontier models with **isolated executable Python `source.py` + `f_bug` witness verification** (zero human gold Lean specification):
1. Do zero-truncation reference-free 6-category ordinal FSC forecasts (`p_0..p_5`) beat the leave-one-task-out constant on proper `RPS` on `>= 2/3` frontier models (`H86a`)?
2. Does isolated executable witness verification (`python3 -I`, scrubbed env, network blocked, 5s timeout, verifying `pre(x) == True` AND `f_bug(x) != source_fn(x)` on concrete inputs while checking referenced theorem names against the full untruncated AST—NEVER claiming Lean kernel proof where only Python differential disagreement ran!) separate real human FSC ratings (`Delta Human < 0`, permutation Holm `m = 3` `p < 0.05` on `>= 2/3` models) with lower `5.0`-control false-flag rate than Experiment 82's truncated `ast.literal_eval` proxy (`H86b`)?

## 2. Frozen Dataset & Isolation Contract
- **Stage 1 (Full-Cohort Structural Statement-Only Audit, `100/100` Wild Files):** Strictly read-only extraction of all `100` agent-generated Lean files (`25` tasks × `4` agents) from `experiments/09_.../rating_task_packet/main_rating_task/`. Separates **statement-level defects** (vacuous `: True` theorem, custom `axiom`, trivial tautology `P -> P`, zero-theorem stub) from **proof-body artifacts** (`sorry` inside `:= by ...`, `native_decide` inside proofs).
- **Stage 2 (Stratified `N = 40` Wild Slice, Zero Truncation):**
  - `20` low-rated artifacts (`mean_human <= 4.0`, taking all available low-rated wild files first, then lowest `< 4.5` if needed, deterministically sorted by `(mean_human, item_id)`).
  - `20` high-rated `5.0` controls, maximizing **same-task matched controls** first before random-task `5.0` controls (seed `2026122586`).
  - Every artifact's prompt receives the complete untruncated `source.py` AND the **complete untruncated signature-only Lean specification (`0` theorems omitted!)**—ZERO human gold Lean specification.
- **Isolated Python Sandbox Executor (`scripts/sandbox_oracle86.py`):**
  - Parses `source.py` AST to identify main function and optional precondition (`pre` / `pre_*`); statically rejects network/OS/file-write imports (`socket`, `urllib`, `http`, `requests`, `os`, `subprocess`, `shutil`, `pathlib`, `open`) in LLM-supplied `f_bug_py` code.
  - Executes `pre(*args)`, `source_fn(*args)`, and `f_bug(*args)` in an isolated `python3 -I` subprocess with `socket.socket` monkey-patched to raise, 5s wall-clock timeout, and memory cap.
  - Witness status taxonomy (strictly honest, zero inflation): `PY_DISAGREE_VERIFIED` (valid literal `x`, `pre(x) == True`, `source_fn(x)` succeeds, `f_bug(x)` succeeds AND `f_bug(x) != source_fn(x)`, and cited theorem symbols verified in untruncated AST), `STATEMENT_DEFECT_VERIFIED` (deterministic statement-level vacuous `: True` / `axiom` / zero-theorem stub), or `UNRESOLVED` (with exact reason: parse fail, precondition false, timeout, exception, `f_bug == source_fn`, or unexecutable).
  - **Explicit claim boundary:** `PY_DISAGREE_VERIFIED` establishes executable Python disagreement (`source.py(x) != f_bug(x)`); it does **not** constitute a Lean 4.22.0 kernel proof that `f_bug` satisfies every wild Lean theorem.

## 3. Preregistered Hypotheses & Uncertainty
- **`H86a` (Proper Ordinal Forecast Bar):** Zero-truncation reference-free 6-category ordinal FSC forecasts (`p_0..p_5`) beat the leave-one-task-out constant on item-histogram `RPS` with `10,000`-draw task-cluster bootstrap 95% CI upper `< 0` on `>= 2/3` frontier models.
- **`H86b` (Verified-Flag Human-Rating Separation):** Artifacts flagged as `PY_DISAGREE_VERIFIED` or `STATEMENT_DEFECT_VERIFIED` have strictly lower mean human FSC ratings than unflagged artifacts (`Delta Human < 0`, `50,000`-draw permutation test Holm `m = 3` `p < 0.05` on `>= 2/3` models).
- **Models (`120` calls = `40` items × `3` frontier models, `$0.00`):** `claude-opus-5-5`, `gemini-4-neon-high`, `gemini-4-carbon-high`.
