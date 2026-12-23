# Experiment 74 — Pre-Registration: Tactic-Assisted Lean 4.22 + Mathlib Witness Verifier & Unconfounded Soundness-Only Witness Ablation

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/74_lean_tactic_witness_verifier_and_unconfounded_witness_ablation_start_23Dec2026/`
- **Spend & Compute:** `$0.00` extra API spend via local included subscriptions (`claude-opus-5-5` Claude Code CLI, `gpt-6-astra` Codex CLI, `gemini-4-neon-high` via Antigravity CLI `agy`; zero paid API keys).
- **Verification:** Local Lean `4.22.0` (+ Mathlib via `LEAN_PATH` from read-only Exp 09 project); axioms strictly subset of `{propext, Classical.choice, Quot.sound}` ONLY (zero `sorryAx`, zero `Lean.ofReduceBool`).

## 1. Scientific Motivation (Closing Both Remaining Exp 73 Limitations)
1. **Part A — Upgraded Tactic-Assisted Lean 4.22 + Mathlib Witness Re-Verification & Replayable Per-Item Receipts (`0` LLM calls):**
   - In Experiment 73, automated witness verification recovered `11–15/16` (`68.8%–93.8%`) on standalone Exp 70 tasks but only `1–2/16` (`6.3%–12.5%`) on Mathlib Exp 71 VB256 tasks, and per-item verification booleans were held transiently in memory.
   - Here we re-verify ALL `192/192` committed Exp 73 Part B responses with a **single-invocation tactic-assisted verifier** (dynamically matching arbitrary conjunct depths `k = 2..15` and discharging `Pre` via `first | trivial | (unfold Pre; omega) | (unfold Pre; decide) | (simp [Pre]; omega) | (simp [Pre]; decide) | (simp [Pre]) | (unfold Pre; norm_num)`), while retaining the identical strict data-only witness allowlist and Lean 4.22.0 kernel axiom boundary.
   - Every single item's verification outcome, exact root-cause failure category (`verified`, `no_witness_sound`, `sanitized_rejected`, `precondition_failed`, `type_or_elaboration_error`, `disproof_failed`, `timeout`), observed axioms, and runtime are persisted to `results/witness_receipts74.jsonl` for 100% independent replay.
2. **Part B — Unconfounded Soundness-Only Witness Ablation on Real VB256 (`32` items × 3 models = `96` calls):**
   - In Experiment 73, comparing `witness_soundness_only` against Exp 71 `M1` (`soundness + completeness`) was confounded by dropping completeness.
   - Here we run `blind_soundness_only` on the EXACT 32 Exp 71 VB256 items (`16` `gold_equiv_rewrite` sound + `16` `subtle_unsound` unsound), using the **identical soundness-only prompt as Exp 73** with ONLY the `witness_lean` requirement removed.
   - This cleanly decomposes Exp 73's `-0.316` to `-0.461` RPS drop into:
     - **Criterion effect (`blind_soundness_only - exp71_M1`):** effect of asking soundness-only vs soundness+completeness.
     - **Pure unconfounded witness-requesting effect (`witness_soundness_only - blind_soundness_only`):** effect of requiring a concrete counterexample witness.

## 2. Pre-Registered Hypotheses
- **H74a (Tactic-Assisted Mathlib Witness Recall at Zero Certified FA):** Certified witness false alarms remain `0/32` (`0.0%`, exact Clopper–Pearson 95% CI `[0.000, 0.109]`) on `3/3` models while Mathlib VB256 verified witness recall strictly improves over Exp 73's `1–2/16` on `>= 2/3` models, with a complete per-item failure-mode breakdown persisted in `results/witness_receipts74.jsonl`.
- **H74b (Unconfounded Witness-Requesting Effect on Soundness-Only VB256):** Two-sided exact $2^{16}$ paired task sign-flip test (Holm `m = 3`) comparing `witness_soundness_only (Exp 73) - blind_soundness_only (Exp 74)` on RPS and clipped CE (`1e-6`).
