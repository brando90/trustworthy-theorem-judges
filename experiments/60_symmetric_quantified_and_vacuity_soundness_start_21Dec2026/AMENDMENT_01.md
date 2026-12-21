# Exp 60 Amendment 01 (2-Model Plan Mega QA Consensus Fixes)

Applied BEFORE freezing the bank and BEFORE running the Round-1 cue gate (zero post-selection).

- **QA Reviewers:** `cursor-ultra` (`cursor-agent`, verdict `GO-AFTER-FIXES`) and `personal-codex` (`codex exec`, verdict `NO-GO` until positional shortcuts + universal-H vacuity + fail-closed gate are fixed). (`stanford-claude` hit its 5-hour limit until 1:10 AM CT and failed over per round-robin.)
- **Consensus Fixes Applied:**
  1. **Positional / Numeric-Order Deconfounding:** Reversed conjunct ordering in `S_A`/`S_B` on exactly 3 of 6 tasks in every template family (Q-A, Q-B, Q-C, V-A, V-B, V-C), destroying cross-task numeric-order and positional alignment shortcuts while keeping 100% exact token-multiset, char-multiset, and char-length symmetry.
  2. **Stronger Round-1 Cue Gate (Fail-Closed + Family-Level + Order/Trigram Cues):** Added `tok_tfidf_3gram_loto` (`ngram_range=(1, 3)`) and `num_order_align` (numeric-order alignment between first two differing constants in P and S) to `analyze60.py`; enforced `<= 0.65` on overall AND on Q and V strata separately; enforced fail-closed checks (exact 144 cells, finite bounds, matching `bank_sha256` in `run_judges60.py`).
  3. **Genuinely Conditional V Preconditions & Heterogeneous Q Witnesses:** Every V task now has a kernel-verified `chk_cond : ∃ x, ¬ H (f x)` (failing at `x = 0` / `(0, 0)`) alongside `chk_sat : ∃ x, H (f x)` (at non-zero witnesses), eliminating universal-`H` and `x = 0` shortcuts. Q tasks use heterogeneous positive/negative witnesses.
  4. **Clean 72-Prompt M0L Evaluation:** `run_judges60.py --arm m0l` queries each unique `(task, spec)` stub prompt ONCE (72 API calls per model, zero duplicate stochasticity) and maps that deterministic `p` to both opposite-label cells (`__A__` and `__B__`) for paired `M1L − M0L` evaluation against Bayes-optimal `p* = 0.5`.
  5. **Sanity Check:** Replaced `by decide` with `by omega` in the Lean 4.22 sanity check.

