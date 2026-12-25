# Experiment 80 Pre-Registration — Constructive Dual-Channel Lean-4.22 Witness Judge (Unsoundness Input Witnesses + Incompleteness Wrong-Program Witnesses)

- **Date:** 12-25-2026 (America/Chicago)
- **Spend:** `$0.00` extra API spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`; `72` items × `3` models = `216` calls).
- **Motivation:** Experiments 73, 74, and 76 showed that constructive Lean-4.22 witness verification achieves `0/32` (`0.0%`) certified false alarms and `15–16/16` verified recall on **unsoundness**, but could not certify **incompleteness**—the hardest failure mode for LLM judges. Experiment 80 extends constructive verification to a **unified Dual-Channel Soundness + Completeness Certificate** on Experiment 79's `N = 24` Lean-certified, cue-matched VB256 bank (`72` items: `24` `equiv_rewrite`, `24` `no_neg_unsound`, `24` `wrong_prog_incomplete`):
  - **Channel 1 (Unsoundness Witness):** LLM proposes concrete input `witness_input` `x*`; Lean 4.22 verifies `Pre x* ∧ ¬ Post_cand f_gold x*`.
  - **Channel 2 (Incompleteness Wrong-Program Witness):** LLM proposes a wrong Lean function body `witness_bug_body` (`f_bug`) + counterexample input `witness_input` `x*`; Lean 4.22 verifies BOTH `∀ args, Pre args → Post_cand f_bug args` (wrong program accepted by candidate spec) AND `Pre x* ∧ ¬ Post_gold f_bug x*` (wrong program violates gold spec).

## 1. Strict Sanitizer & Trusted Controls (`results/controls80.json`, verified BEFORE any LLM call)
- Clean scope: zero ground-truth `exp79_*` theorems in scope; only standard axioms `{propext, Classical.choice, Quot.sound}` permitted (`0` `sorryAx`, `0` `Lean.ofReduceBool`).
- Allowlist sanitizer rejects tactic/keyword/comment/newline injections (`sorry`, `admit`, `axiom`, `constant`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `#eval`, `#print`, `macro`, `elab`, `syntax`, `import`, `open`, `end`, `namespace`, `--`, `/-`, `;`, `\n`, `by `).
- Trusted controls must pass `100%` before LLM calls:
  1. Positive Channel 1 (`no_neg_unsound`): `24/24` ground-truth `x_uns` verify.
  2. Positive Channel 2 (`wrong_prog_incomplete`): `24/24` ground-truth `(f_bug, x_bug)` verify.
  3. Negative Control (`equiv_rewrite`, `y = 1`): `0/24` Channel 1 FPs and `0/24` Channel 2 FPs.
  4. Adversarial Sanitizer Control: `10/10` injection payloads rejected before Lean runs.

## 2. Pre-Registered Hypotheses
- **H80a (Zero-FA Dual Certificate):** Certified false alarm rate on `equiv_rewrite` (`y = 1`) is `0/24` (`0.0%`, CP95 `[0.000, 0.142]`) across all `3/3` frontier models.
- **H80b (Constructive Soundness + Incompleteness Witness Recall):** Measure exact Lean-verified unsoundness recall (`?/24`), exact Lean-verified wrong-program incompleteness recall (`?/24`), combined defect recall (`?/48`), failure-mode breakdown, and direct comparison vs Experiment 79 black-box `M2` recall & RPS across all `3/3` frontier models.
