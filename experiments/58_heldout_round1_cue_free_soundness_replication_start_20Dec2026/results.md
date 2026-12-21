# Experiment 58 Results: Held-Out Round-1 Cue-Free Soundness Replication

- **Experiment ID:** `58_heldout_round1_cue_free_soundness_replication_start_20Dec2026`
- **Date:** 2026-12-20
- **Preregistration:** `PREREG.md` (`daf2705b`), amended by `AMENDMENT_01.md` and frozen together with `scripts/build_bank58.py`, `scripts/analyze58.py`, and `results/bank58_frozen.json` in commit `994b2d43` prior to executing the Round-1 cue gate (following 2-model Plan Mega QA by `personal-codex` `gpt-6.3-astra` and `cursor-ultra` `cursor-agent`).
- **Frozen Bank & Gate Artifacts:**
  - `results/bank58_frozen.json` SHA-256: `0fa819bc34f8fde46a1683bbed647ef4eea61371af1b02fee87a842b0d045c67` (`N = 36` unseen pure-Lean 4.22 tasks, `144` M1L cells + `144` byte-identical M0L stub cells).
  - `results/gate58_round1.json` (committed alongside this report).
- **Pre-Registered Verdict:** **`GATE_FAILED` (Round-1 Hard Stop; 0 judge API calls executed; $0 spend)**

## 1. Executive Summary
Under the pre-registered Round-1 fail-stop rule (zero post-selection, no Round-2 redesign allowed), **Exp 58 halted at the Round-1 cue gate** before calling any LLM judge. Because zero judge calls were made, **Exp 54 is neither replicated nor refuted** by this experiment.

Two factual observations from the Round-1 gate audit (`44` scorer rows across `N = 36` tasks):
1. **Exp-54-family cues on this held-out bank passed the Round-1 bar (`UCI <= 0.65`):** All Exp-54-family single-feature cues (`g3a`, `g3a_exact`, `g3b`, `g3c`, `g3e`, `g3f`, `val`, `spec_len`, `prog_len`, `lit_sum`, etc.), LOTO `g3d_logit` (`0.5417 [0.5139, 0.5764]`), LOTO `g3h_forest` (`0.5278 [0.5069, 0.5556]`), LOTO `tok_tfidf_loto` (`0.5000 [0.5000, 0.5000]`), and LOTO `len_loto` (`0.5000 [0.5000, 0.5000]`) remained below `0.65`. *(Implementation disclosure: `analyze58.py` sets `g3f = 0` because these pure-Lean integer/list tasks contain no string or character literals, and uses the 18-operator list `OPS` defined in `scripts/analyze58.py` rather than the shorter list sketched in `AMENDMENT_01.md`.)*
2. **Two Plan-QA operator × output LOTO adversaries failed (`2/44` rows):** `op_x_out_rf_inv` = `0.5764 [0.4792, 0.6667]` and `op_x_out_logit_inv` = `0.5694 [0.4722, 0.6667]` (forward directions: `0.4236 [0.3333, 0.5208]` and `0.4306 [0.3333, 0.5278]`). Both 95% per-scorer bootstrap CIs include `0.5000`, which neither establishes nor excludes exploitable cues. The complementary forward-`<0.5` / inverted-`>0.5` pattern is *consistent with* LOTO anti-prediction under small balanced operator strata, though not proven by a fold-skew diagnostic. Because the per-scorer 95% bootstrap CIs (without simultaneous coverage adjustment) reached `0.6667 > 0.65` at `N = 36`, a proposed design choice for subsequent banks is a larger task count (e.g. `N >= 48`) and avoiding tiny balanced operator strata.

## 2. Round-1 Cue Gate Results (`N = 36` tasks, `144` cells, `B = 10,000` task-cluster bootstrap, seed `20261220`)
*(No judge models were called; hence no judge proper scores RPS/CE, TVD/ECE diagnostics, or Spearman/Pearson correlations are reported.)*

| Scorer | Crossed Win (ties = 0.5) | 95% Per-Scorer Bootstrap CI | Gate (`UCI <= 0.65`) |
|---|---:|---:|:---:|
| `op_x_out_rf_inv` | `0.5764` | `[0.4792, 0.6667]` | **FAIL** |
| `op_x_out_logit_inv` | `0.5694` | `[0.4722, 0.6667]` | **FAIL** |
| `g3d_logit` | `0.5417` | `[0.5139, 0.5764]` | PASS |
| `g3h_forest` | `0.5278` | `[0.5069, 0.5556]` | PASS |
| `tok_tfidf_loto` (both signs) | `0.5000` | `[0.5000, 0.5000]` | PASS |
| `len_loto` (both signs) | `0.5000` | `[0.5000, 0.5000]` | PASS |
| All single-feature cues (both signs) | `0.5000` | `[0.5000, 0.5000]` | PASS |
| `op_x_out_logit` (forward) | `0.4306` | `[0.3333, 0.5278]` | PASS |
| `op_x_out_rf` (forward) | `0.4236` | `[0.3333, 0.5208]` | PASS |

## 3. Lean 4.22 Kernel Verification, QA & Spend Audit
- **Lean 4.22 verification:** `scripts/build_bank58.py` verified `36/36` tasks (`144/144` cells, `576/576` obligations) with `/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean` on SNAP `skampere1` CPU (checker sanity test passed: accepted `2 + 2 = 4`, rejected `2 + 2 = 5`; all `#print axioms` outputs checked to exclude `Lean.ofReduceBool`, `Lean.trustCompiler`, and `sorryAx`).
- **2-Model Results Mega QA:** `personal-codex` (`gpt-6.3-astra`) and `cursor-ultra` (`cursor-agent`) both independently reproduced `analyze58.py gate` and returned `ACCEPT-WITH-FIXES` (`qa/results_qa/`); all consensus fixes are applied above.
- **Judge calls & spend:** `0` gateway calls, `0` Gemini API calls, `$0.00` extra spend.

## 4. Next Step
Proceed to **Exp 59** (Quantified `∀` & Vacuity `P → Q` Soundness Bank) to test whether frontier judges remain at ceiling or separate on universally quantified and vacuous-precondition Lean 4.22 specs.

