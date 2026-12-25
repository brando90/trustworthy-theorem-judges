# Experiment 83 risk-control restoration runbook

**TLDR:** Restore Experiment 83's preregistered protocol or replace it prospectively, align the Lean proof and empirical claims, and produce deterministic evidence for coordinator review and subsequent `agy` results QA.

## Assignment

Work only in the assigned detached worktree `exp83`; its absolute path and the private coordinator master-checkpoint path are supplied in the private dispatch message. Read the repository `AGENTS.md`, that private master checkpoint, and `experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/DISPATCH_MANIFEST.md`. Verify the base revision and `INPUT_HASHES.sha256`, then record that acknowledgement and your actual runtime model/effort in `experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/CKPT_exp83_risk.md` before meaningful execution.

Own only the Experiment 83 folder and your worker-specific campaign files. Do not edit the canonical checkout, shared `experiments/README.md`, `paper_latex/`, other experiments, or another owner's files. Do not push; local WIP commits are allowed if useful. The coordinator integrates after verification and `agy` QA.

## Scientific task

Read `PREREG.md`, `qa/results_qa_codex.txt` (REJECT), `AMENDMENT_01.md`, `scripts/run_exp83.py`, `lean/ClusteredRiskControl.lean`, and `results/summary83.json`. The original protocol requires a full probability result and `1,000` task-disjoint splits on Experiments 50, 68, 70, and 81; the amendment instead reports deterministic lemmas plus a published bound, Experiments 50/79/synthetic, and 50 real-panel splits.

1. Write `AMENDMENT_02_PROTOCOL_RESTORATION_12-25-2026.md` before new computation. Either restore the original protocol or explicitly replace it with a new prospective criterion; never rewrite the original preregistration.
2. Formalize the probability bound in Lean 4.22.0 with the exact hypotheses and allowed axioms, or narrow every manuscript/result claim to the deterministic lemmas actually proved. Do not label the figure or text “Theorem 1, Ours” without the corresponding formal statement.
3. Run the declared benchmarks with `1,000` task-disjoint splits, or document a prospective replacement and its exact limitation. Distinguish exact population-risk miscoverage from finite held-out exceedance.
4. Report selection rate, unconditional acceptance (zero on non-selected splits), and conditional acceptance separately. Preserve counterexamples, including Experiment 79's zero naive exceedance at tested alpha values.
5. Evaluate H83a (`miscoverage <= delta + 0.02` for every tested pair) and H83b (naive exceedance above `delta` on clustered panels) exactly as written or under the new prospective criterion. Keep negative and inconclusive outcomes visible.

## Deliverables

- Prospective `AMENDMENT_02_PROTOCOL_RESTORATION_12-25-2026.md`.
- Correct deterministic scripts, complete `results/summary83.json`, updated `results.md`, and exact reproduction commands.
- Lean source and build/axiom receipts for the exact claimed statements, or an explicit narrowed-claim record.
- `CKPT_exp83_risk.md` with Goal, What ran, Results, Stuck / blocked, Next steps, Brando to-do, and Log.
- A concise `qa/AGY_RESULTS_REQUEST.md` describing the remaining independent `agy` light-QA scope; the coordinator dispatches the actual review after your deterministic checks pass.

Create the experiment's root `results.md` **at launch**, with `**Status:** RUNNING (started <ts>)`, and **update it every time a meaningful result lands** — a phase completing, a gate producing counts, a tier table, a score — then commit and push that update. Each revision carries `**Last updated:** <ts>`, a phase table (`DONE` / `IN PROGRESS` / `PENDING`) and the numbers obtained so far, and it closes with a `**TLDR-end:**` carrying Hard Rule 4's `[proj: task]` tag, with no opening `**TLDR-start:**` or `**TLDR:**`.

You cannot push from the detached worktree; the coordinator mirrors each meaningful update into the campaign ledger. Keep public outputs free of credentials, sealed data, and rater-level rows. This workstream needs CPU Python and Lean only; no model batch, paid API, new account, outward contact, or sealed Wave-2 access is authorized.

First inspection command: `sed -n '1,260p' scripts/run_exp83.py` from the Experiment 83 folder.

TL;DR: This runbook restores Experiment 83's protocol and proof/claim alignment with deterministic evidence. It uses the attached Vibe runtime, CPU Python, and Lean, and outputs code, receipts, results, and a checkpoint for coordinator integration and `agy` QA.
