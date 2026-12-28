# Experiment 90 Pre-Registration — Systematic Prevalence & Lean 4.22.0 Obligation-Gap Audit of All 58 Unanimous-5/5 Top-Rated Real VeriBench Specifications

**Date:** 12-28-2026
**Status:** PRE-REGISTERED (frozen before any Phase 1 model call)
**Target Project Goal:** Make AI-written formal specifications trustworthy by testing whether human top ratings (unanimous 5/5) and frontier LLM coverage judges miss Lean-4.22.0-provable missing required guarantees across the entire top-rated wild VeriBench cohort (generalizing Experiment 89 from `N = 1` to all `N = 58` unanimous-5/5 files across `19` tasks).

## 1. Research Question & Motivation

Experiment 89 proved in Lean 4.22.0 that one top-rated wild specification (`task_15_prime_fibonacci_search/agent_4.lean`, rated `5/5` by two human experts) narrows the reference precondition and admits an altered function that violates a required reference guarantee even on a shared input. However, Experiment 89 audited only the four files flagged by Experiment 86's Python-disagreement filter (`N = 1` top-rated file), leaving open how frequently unanimous-`5/5` top-rated AI formalizations actually miss a required guarantee, how often unverified LLM screeners hallucinate false gaps on `5/5` files, and how existing coverage judges (`H4` Argon, Opus, Astra, and their 3-judge average) score any Lean-verified broken `5/5` files.

## 2. Frozen Population (Zero Cherry-Picking)

- **Source freeze:** Canonical `254`-rating new-cohort freeze (`100` wild agent-generated Lean files across `25` VeriBench tasks, identical to Experiments 50, 77, 78, 87, 88, 89; zero sealed Wave-2 data touched).
- **Exact denominator:** All **`N = 58`** files with unanimous `5/5` human ratings (`all(r == 5)`), spanning **`19` distinct tasks** and **`150` individual `5/5` ratings** (`2`–`3` human experts per file), with every `source.py`, `reference.lean`, and `agent_*.lean` SHA-256 pinned in `results/manifest58.json` prior to any model call.
- **Zero truncation:** Every file's full `source.py`, full `gold_lean/reference.lean`, and full `agent_lean/agent_*.lean` (max combined size `98,943` bytes) is supplied verbatim to both screeners.

## 3. Two-Phase Protocol

### Phase 1 — Dual-Family Full-File Obligation Screen (`116` calls, `$0.00` cash spend)
Two independent frontier model families screen all `58/58` files with **zero human-rating disclosure** and **zero tool access**:
- **Screener A (`claude-opus-5-5`):** Claude Code CLI (`CLAUDE_CONFIG_DIR="$HOME/.claude-vals"`, `--model claude-opus-5-5 --effort high --tools "" --strict-mcp-config`).
- **Screener B (`gpt-6-astra`):** Codex CLI (`personal-codex` `~/.codex`, `-m gpt-6-astra -c model_reasoning_effort="high" --sandbox read-only`).

Both receive identical instructions to report ONLY **statement-level obligation gaps** (explicitly excluding proof-body `sorry`, `native_decide`, benign `Int` + `0 <= n` vs `Nat` representation differences, helper naming, or extra lemmas):
1. `domain_narrowing`: candidate `Pre` rejects a concrete valid input admitted by `reference.lean` and `source.py`.
2. `missing_postcondition_clause`: candidate omits or weakens a required `reference.lean` guarantee so a concrete wrong function `f_bug` satisfies candidate statements yet violates `reference.lean`.
3. `unsound_statement`: a candidate theorem statement contradicts `source.py` or `reference.lean` on an admitted input.
4. `missing_main_spec`: candidate never specifies the target function's main behavior.

### Phase 2 — Deterministic Lean 4.22.0 Verification of EVERY Union-Flagged File
Every file where EITHER Screener A OR Screener B returns `has_gap == true` enters Phase 2 (zero cherry-picking; no flagged file skipped):
- Each flagged file is audited directly against its verbatim `source.py`, `reference.lean`, and `agent_*.lean`.
- A file is counted as a **Lean-verified statement-level gap** ONLY if a standalone Lean 4.22.0 module compiles cleanly with standard axioms only (`{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero `Lean.ofReduceBool`) proving:
  - strict domain narrowing (`∃ x, RefPre x ∧ ¬CandPre x`) on a non-trivial input (not a benign `Nat` vs `Int >= 0` type encoding), OR
  - implication failure (`∃ f, CandObligations f ∧ ¬RefObligation f`) exhibiting a concrete wrong function `f` satisfying the candidate's extracted specification obligations while violating a `reference.lean` clause, OR
  - statement unsoundness (`∃ x, CandPre x ∧ ¬CandPost (true_fn x) x`).
- Every Phase 1 flag that does NOT yield a Lean-verified statement-level gap is recorded verbatim as a **screener false positive** (with exact categorization: benign representation/type difference, misread candidate theorem, proof-only `sorry`, or reference-over-specification/non-gap).

## 4. Pre-Registered Hypotheses & Falsifiers

- **H90a (Beyond-N=1 Prevalence of Missing Guarantees in Unanimous-5/5 Specs):**
  - *Confirmed iff:* At least `k >= 2` distinct unanimous-`5/5` files across at least `m >= 2` distinct tasks (strictly beyond Experiment 89's single `task_15/agent_4` case) receive Lean-4.22.0-verified statement-level gap proofs.
  - *Falsified / Not Confirmed iff:* `k <= 1` or `m <= 1` (in which case we report the exact upper Clopper–Pearson 95% prevalence bound on `N = 58` files / `19` tasks).
- **H90b (Unverified LLM Screeners Have Non-Zero False Positives Requiring Lean Checking):**
  - *Confirmed iff:* At least one of the two frontier screeners produces `>= 1` false-positive statement-gap flag on the `58` unanimous-`5/5` files that fails Phase 2 obligation/Lean verification (quantifying exact precision, recall against the audited union, and Cohen's $\kappa$ between Opus 5.5 and GPT-6 Astra).
- **H90c (Human & Existing Coverage-Judge Blindness):**
  - Descriptive & diagnostic: for every Lean-verified broken `5/5` file, report all frozen human ratings (all `5/5`) and saved `H4` distributional forecasts (`Argon`, `Opus`, `Astra`, `3-judge average`: expected rating and `P(rating = 5)`), testing whether the 3-judge average assigns `mean >= 4.5` and `P(5) >= 0.50` to the majority of verified-gap files.

## 5. Non-Claims & Boundaries

- Phase 1 screens all `58` unanimous-`5/5` files; any file unflagged by BOTH Opus 5.5 and GPT-6 Astra is not manually proved complete in Lean, so `k/58` is a **verified lower bound on statement-gap prevalence** among the `58` top-rated files (with an exact Clopper–Pearson 95% CI on `k/58`).
- Proof-body `sorry` counts inside the `58` files are reported separately as proof-completeness diagnostics, never conflated with statement-level coverage gaps.
- No human ratings are altered, no sealed Wave-2 data is opened, and `$0.00` new paid API spend is incurred.
