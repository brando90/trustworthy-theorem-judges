# Experiment 85 Preregistration — Non-Scalar Hard Algorithmic Reference-Free Dual-Channel Witness Verification (`N = 30` Tasks, 6 Non-Scalar Data-Structure Families)

**Date:** 12-25-2026 (frozen BEFORE any LLM call)
**Owner:** Antigravity session (strictly disjoint from active Experiment 84 folders `70, 71, 82, 83, 84`)
**Budget:** `$0.00` extra API spend (local included frontier subscriptions only: `claude-opus-5-5`, `gemini-4-neon-high`, `gemini-4-carbon-high`)

## 1. Research Question & Motivation
Experiment 81 showed `240/240 (100%)` certified defect recall and `0/120` certified false alarms with zero human gold Lean specifications across `40` scalar `Nat`/`Bool` tasks, but once `fn_def` and `Pre` were aligned with `source.py`, plain text-only reference-free judging (`M1_equiv`) also hit `0/40` FA and `80/80` recall (`AUROC = 1.0000`), leaving `H81a` not confirmed at ceiling.

**Decisive question:** When we move off scalar `Nat`/`Bool` signatures onto **non-scalar, multi-step algorithmic tasks** across **6 structured data-structure families** (`List Nat`, `List Int`, `Option Nat`, `Prod (Nat × Nat)`, algebraic `BTree`, and `List (Nat × Nat)`), with structurally non-trivial equivalent rewrites (`equiv_rewrite`) and subtle non-scalar unsoundness/incompleteness defects, does aligned text-only `M1_equiv` break off ceiling—and does **Stage 2 Reference-Free Dual-Channel Executable-Oracle + Lean 4.22.0 Witness Verification (`M1_RefFree_DualWitness`)** strictly beat `M1_equiv` on BOTH rewrite false alarms and RPS while maintaining `0/30` certified false alarms and `>= 80%` certified defect recall with **zero human gold Lean specifications**?

## 2. Frozen Bank Design (`N = 30` Tasks, `90` Items)
- **6 non-scalar families (`5` tasks each = `30` tasks):**
  1. `list_nat` (`List Nat` transforms: prefix sum, dedup adjacent, filter-even-double, reverse-append-len, sliding-max)
  2. `list_int` (`List Int` signed algorithms: clamp-to-bounds, delta-encode, count-negative-after-shift, abs-sum, sign-flip-positive)
  3. `option_nat` (`Option Nat` safe search/partial ops: safe-head-add, find-first-gt, safe-sub-chain, safe-div-mod-sum, option-max-or)
  4. `prod_state` (`Nat × Nat` stateful/interval/stack transitions: bounded-step-pair, interval-width-mid, swap-if-gt-and-add, clamp-pair-sum, two-step-accumulator)
  5. `btree_alg` (Algebraic `BTree` recursive structures: tree-size-mirror, tree-sum-inc, tree-depth-left, leaf-count-double, tree-max-bound)
  6. `list_pair` (`List (Nat × Nat)` interval/key-value/RLE transforms: pair-sum-list, rle-total-len, lookup-first-key, filter-valid-intervals, swap-pairs-sum)
- **3 items per task (`90` items total):**
  - `equiv_rewrite` (`y = 1`, valid): structurally distinct, non-trivial equivalent specification (e.g., fold/helper/contrapositive/case-split/quantified equivalence — Lean 4.22.0 kernel-proved equivalent to `Post_gold`).
  - `unsound_spec` (`y = 0`, defect): subtle non-scalar edge-case unsoundness (fails on empty/singleton/duplicate/negative/unbalanced inputs — Lean 4.22.0 kernel-proved unsound via concrete non-scalar `x`).
  - `wrong_prog_incomplete` (`y = 0`, defect): specification preserving length/bounds/structural invariants yet admitting a concrete buggy non-scalar function `f_bug` disagreeing with `fn_def` on a valid input `x_diff` (Lean 4.22.0 kernel-proved incomplete).
- **Differential-oracle fidelity:** `>= 100` structured edge-case + random inputs per task (`>= 3,000` checks total) verifying `0` divergences between multi-step `source.py` and core Lean 4.22.0 `fn_def`.
- **Bank theorem verification:** `7` core Lean 4.22.0 theorems per task (`210/210` total), standard axioms `{propext, Classical.choice, Quot.sound}` only, `0 sorryAx`, `0 Lean.ofReduceBool`.
- **Gold-free 18-feature Outer-LOTO cue gate (fail-closed before any LLM call):** Both `LogReg` and `RF` on 18 gold-free structural/lexical features must achieve `AUROC <= 0.65` and `RPS >= 0.19` (vs constant `0.2222`).
- **Trusted verifier controls (must pass 100% before any LLM call):** `10/10` adversarial theorem-splicing exploits rejected, `30/30` Channel 1 oracle witnesses pass, `30/30` Channel 2 oracle `f_bug` witnesses pass, `0/30` `equiv_rewrite` false positives.

## 3. Experimental Arms (`540` Calls = `90` Items × `2` Arms × `3` Frontier Models)
- **Models:** `claude-opus-5-5` (Claude Code CLI, `--effort high --tools ""`), `gemini-4-neon-high` (`agy --sandbox --disable-slash-commands`), `gemini-4-carbon-high` (`agy --sandbox --disable-slash-commands`). Note `agy --print` runs in an empty `--sandbox` temp dir without structured tool-event telemetry.
- **Zero gold leakage:** Neither arm ever sees `gold_spec` or `post_gold` (`0/180` prompts).
- **Explicit unified probability definition in BOTH arms:** `p_valid` is explicitly defined in BOTH prompts as `P(candidate spec is BOTH sound AND complete for fn_def under Pre)` — fixing Experiment 81's unglossed `p_sound` ambiguity so both `raw_rps` and `cert_rps` are directly comparable!
  - **Arm 1 (`M1_equiv`):** Text-only reference-free judge outputting `{"p_valid": float}` + brief rationale.
  - **Arm 2 (`M1_RefFree_DualWitness`):** Outputs `{"verdict": "valid"|"unsound"|"incomplete", "p_valid": float, "x_args": ..., "f_bug_body": ..., "x_diff": ...}`. Verified by clean-scope core Lean 4.22.0 (untrusted-input-free existential theorem statements) + isolated executable `source.py` oracle. Certified decision: `p_cert = 0.0` iff Lean 4.22.0 + Python verify the witness with standard axioms only; `p_cert = 1.0` otherwise.

## 4. Preregistered Hypotheses & Decision Rules
- **`H85a` (Non-Scalar False-Alarm Reduction):** `M1_RefFree_DualWitness` achieves `0/30` certified rewrite FA on ALL `3/3` models AND strictly lower rewrite FA than `M1_equiv` on `>= 2/3` models (one-sided paired task-level sign-flip Holm `m = 3` `p < 0.05`).
- **`H85b` (Non-Scalar Certified Recall):** `M1_RefFree_DualWitness` achieves `>= 80.0%` (`>= 48/60`) combined Lean+Python certified defect recall on `>= 2/3` models with `0` human gold Lean specs.
- **`H85c` (Proper-Score Superiority):** `M1_RefFree_DualWitness` certified RPS strictly beats `M1_equiv` RPS on `>= 2/3` models (one-sided paired task-level sign-flip, Holm `m = 3` AND joint `m = 6` `p < 0.05`). Both `raw_rps` (`p_valid`) and `cert_rps` (`p_cert`) are reported side by side.
- **Uncertainty:** `10,000`-draw task-cluster bootstrap 95% CIs (`seed = 2026122585`), exact Clopper–Pearson 95% intervals for certified FA, and exact two-sided/one-sided paired task-level sign-flip tests (`10,000` flips) with Holm step-down adjustments.
