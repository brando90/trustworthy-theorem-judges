# Experiment 70 joint diagnostics runbook

**TLDR:** Implement the missing Experiment 70 joint diagnostics on the frozen bank, preserve the original and amended gates separately, and measure or narrow the branch-literal confound. Deliver deterministic code, receipts, results, and a resumable checkpoint in the assigned worktree.

## Assignment

Work only in the assigned detached worktree `exp70`; its absolute path and the private coordinator master-checkpoint path are supplied in the private dispatch message. Read the repository `AGENTS.md`, that private master checkpoint, and `experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/DISPATCH_MANIFEST.md`. Verify the base revision and `INPUT_HASHES.sha256`, then record that acknowledgement and your actual runtime model/effort in `experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/CKPT_exp70_joint.md` before meaningful execution.

Own only the Experiment 70 folder and your worker-specific files in the campaign folder. Do not edit the canonical checkout, shared `experiments/README.md`, `paper_latex/`, other experiments, or another owner's files. Do not push; local WIP commits are allowed if useful. The coordinator integrates after verification.

## Scientific task

Read `AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md`, the original preregistration, `scripts/gate70.py`, the frozen bank, and existing receipts. The erratum states that token-cosine, character-ngram, and leave-one-task-out (LOTO) joint classifiers did not run; only token-Jaccard and shared-token diagnostics exist.

1. Write a prospective amendment before new analysis. Preserve the original preregistration and all frozen inputs and hashes.
2. Implement and run every amended joint diagnostic on the frozen bank, with explicit features, denominators, train/test separation, and uncertainty.
3. Report the original Clopper–Pearson 95% upper-bound gate `<= 0.60` and the post-run amended accuracy gate `<= 0.5001` separately. The recorded `32/64` result and upper bound `0.6276771371043941` must not be rewritten as an original-gate pass.
4. Measure the branch-literal overlap affecting `12/12` examined cells in both non-stubbed M1L arms. Use a confound-controlled analysis where feasible; otherwise narrow the M1L and H70c non-inferiority claims explicitly. Do not generalize the M0L construction to M1L.
5. Reproduce all new outputs deterministically and preserve negative or inconclusive findings.

## Deliverables

- Prospective `AMENDMENT_02_JOINT_DIAGNOSTICS_12-25-2026.md`.
- New or extended deterministic scripts and complete JSON receipts under Experiment 70 `results/`.
- Updated Experiment 70 `results.md` with actual counts, uncertainty, gate outcomes, and limitations.
- `CKPT_exp70_joint.md` with Goal, What ran, Results, Stuck / blocked, Next steps, Brando to-do, and Log.
- Exact reproduction commands and outcomes. No closure claim unless every amended diagnostic actually ran and the confound is controlled or the affected claims are narrowed.

Create the experiment's root `results.md` **at launch**, with `**Status:** RUNNING (started <ts>)`, and **update it every time a meaningful result lands** — a phase completing, a gate producing counts, a tier table, a score — then commit and push that update. Each revision carries `**Last updated:** <ts>`, a phase table (`DONE` / `IN PROGRESS` / `PENDING`) and the numbers obtained so far, and it closes with a `**TLDR-end:**` carrying Hard Rule 4's `[proj: task]` tag, with no opening `**TLDR-start:**` or `**TLDR:**`.

You cannot push from the detached worktree; the coordinator mirrors each meaningful update into the campaign ledger. Keep public outputs free of credentials, sealed data, and rater-level rows. Use existing local artifacts and deterministic computation; no new model batch is authorized in this workstream.

First inspection command: `sed -n '1,280p' scripts/gate70.py` from the Experiment 70 folder.

TL;DR: This runbook closes Experiment 70's missing diagnostics with frozen inputs and explicit gate/confound reporting. It uses the attached Vibe runtime and local deterministic tools, and outputs code, receipts, results, and a checkpoint for coordinator review.
