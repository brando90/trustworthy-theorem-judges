# Experiment 59 Results: Quantified (`∀`) & Crossed-Vacuity (`P → Q`) Soundness Bank

- **Experiment ID:** `59_quantified_and_vacuity_soundness_ceiling_breaker_start_20Dec2026`
- **Date:** 2026-12-20
- **Preregistration:** `PREREG.md` (`e29ea433`), amended by `AMENDMENT_01.md` and frozen together with `scripts/build_bank59.py`, `scripts/analyze59.py`, `scripts/run_judges59.py`, `results/bank59_frozen.json`, and `results/bank59_m0l.json` in commit `759e3bc1` prior to executing the Round-1 cue gate (following 2-model Plan Mega QA by `personal-codex` `gpt-6.3-astra` and `cursor-ultra` `cursor-agent`).
- **Frozen Bank & Gate Artifacts:**
  - `results/bank59_frozen.json` SHA-256: `50adbbddabe4cc0cdaf3a53f3f378d870c3f263137b82ed28dfc9d809706dd7d` (`N = 32` tasks: `16` Q + `16` V; `128` M1L cells + `128` byte-identical M0L stub cells).
  - `results/gate59_round1.json` (committed alongside this report).
- **Pre-Registered Verdict:** **`GATE_FAILED` (Round-1 Hard Stop; 0 judge API calls executed; $0 spend)**

## 1. Executive Summary
Under the pre-registered Round-1 fail-stop rule (zero post-selection, no Round-2 redesign allowed), **Exp 59 halted at the Round-1 cue gate** before calling any LLM judge. Because zero judge calls were made, **neither H59a (program-body skill) nor H59b (ceiling-breaking) was tested**.

Across `42` per-scorer rows on `N = 32` tasks (`128` cells), **`6/42` rows exceeded the `0.65` upper-CI design bar**:
- **Overall (`N = 32`):** `tok_jaccard-` = `0.7695 [0.6875, 0.8477]`, `struct_loto_logit` = `0.7695 [0.6914, 0.8477]`, `char_jaccard-` = `0.7109 [0.6328, 0.7930]`, `struct_loto_rf` = `0.6992 [0.5977, 0.7969]`, `lit_overlap-` = `0.6914 [0.6211, 0.7656]`, `tok_tfidf_loto` = `0.6172 [0.5625, 0.6797]`.
- **Diagnostic sub-family breakdown (per Amendment 01):** Both sub-families exhibited diagnostic threshold exceedances — Sub-family Q (`n = 16`, worst `tok_jaccard-` = `0.6797 [0.5703, 0.7891]`, `4` exceeding rows: `tok_jaccard-`, `char_jaccard-`, `struct_loto_logit`, `struct_loto_rf`; `lit_overlap-` = `0.5625`, did not exceed) and Sub-family V (`n = 16`, worst `struct_loto_logit` = `0.8750 [0.7656, 0.9688]`, `6` exceeding rows, including lexical `tok_jaccard-` = `0.8594` and `lit_overlap-` = `0.8203`).

**Root cause & preregistration disclosure:**
- **Sub-family V:** Program constants echoed verbatim in matching specifications (e.g., `v01_mod4_parity`: `f x = 4 * x + 2` paired with `(f x) % 2 = 0 → (f x) % 4 = 2`), letting purely lexical scorers (`tok_jaccard-`, `lit_overlap-`) achieve tie-adjusted crossed-win rates of `82%–86%` and structural logistic regression (`struct_loto_logit`) reach `87.5%`.
- **Sub-family Q:** Exceedances were driven by token/character/structural overlap (`tok_jaccard-` = `68.0%`, `char_jaccard-`, `struct_loto_*`) rather than numeric literal overlap (`lit_overlap-` = `56.25%`).
- **Preregistration deviation disclosure:** `9/32` tasks (`5` Q, `4` V) violated the equal-specification-character-length invariant (`len(S_A) != len(S_B)`); length-only scorers (`len_loto`, `spec_len`) nevertheless remained at `0.5000`.

## 2. Round-1 Cue Gate Results (`N = 32` tasks, `128` cells, `B = 10,000` task-cluster bootstrap, seed `20261220`)
*(No judge models were called; hence no judge proper scores RPS/CE, TVD/ECE diagnostics, or Spearman/Pearson correlations are reported. Per-scorer 95% bootstrap CIs are unadjusted for multiplicity across the 42 rows.)*

| Scorer | Crossed Win (ties = 0.5) | 95% Per-Scorer Bootstrap CI | Gate (`UCI <= 0.65`) |
|---|---:|---:|:---:|
| `tok_jaccard-` | `0.7695` | `[0.6875, 0.8477]` | **FAIL** |
| `struct_loto_logit` | `0.7695` | `[0.6914, 0.8477]` | **FAIL** |
| `char_jaccard-` | `0.7109` | `[0.6328, 0.7930]` | **FAIL** |
| `struct_loto_rf` | `0.6992` | `[0.5977, 0.7969]` | **FAIL** |
| `lit_overlap-` | `0.6914` | `[0.6211, 0.7656]` | **FAIL** |
| `tok_tfidf_loto` | `0.6172` | `[0.5625, 0.6797]` | **FAIL** |
| `len_loto` (both signs) | `0.5000` | `[0.5000, 0.5000]` | PASS |
| All Lean-only single-feature cues (`→`, `∀`, `%`, `0`, `≤`, etc.) | `0.5000` | `[0.5000, 0.5000]` | PASS |

## 3. Lean 4.22 Kernel Verification, QA & Spend Audit
- **Lean 4.22 verification:** `scripts/build_bank59.py` verified all `32/32` tasks (`128/128` cells) with `/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean` on SNAP `skampere1` CPU. Checker sanity test passed (accepted `2 + 2 = 4`, rejected `2 + 2 = 5`). Every `#print axioms` output satisfied the trusted-axiom whitelist `{propext, Classical.choice, Quot.sound}` (zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`).
- **2-Model Results Mega QA:** `personal-codex` (`gpt-6.3-astra`) and `cursor-ultra` (`cursor-agent`) both independently reproduced `analyze59.py gate` and returned `ACCEPT-WITH-FIXES` (`qa/results_qa/`); all consensus fixes are applied above.
- **Judge calls & spend:** `0` gateway calls, `0` Gemini API calls, `$0.00` extra spend.

## 4. Proposed Next Step (Batch 3)
Before running frontier judges on quantified/vacuity or completeness banks (Exp 60+), enforce literal-disjointness and matched token-Jaccard across all 4 cells by construction (e.g., algebraic parity/range invariants such as `x * (x + 1)` vs `x * (x + 1) + 1` or derived predicates that never echo program constants or comparison operators verbatim in `S_A` or `S_B`), plus strict `len(S_A) == len(S_B)` assertions in the generator.

