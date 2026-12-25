# Experiment 71 original-label validation runbook

**TLDR:** Audit every original Experiment 71 `subtle_incomplete` row with a checked wrong program or a checked redundancy proof, then recompute only the claims supported by the validated rows. Deliver per-row evidence and a resumable checkpoint without silently relabeling the bank.

## Assignment

Work only in the assigned detached worktree `exp71`; its absolute path and the private coordinator master-checkpoint path are supplied in the private dispatch message. Read the repository `AGENTS.md`, that private master checkpoint, and `experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/DISPATCH_MANIFEST.md`. Verify the base revision and `INPUT_HASHES.sha256`, then record that acknowledgement and your actual runtime model/effort in `experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/CKPT_exp71_labels.md` before meaningful execution.

Own only the Experiment 71 folder and your worker-specific campaign files. Do not edit the canonical checkout, shared `experiments/README.md`, `paper_latex/`, other experiments, or another owner's files. Do not push; local WIP commits are allowed if useful. The coordinator integrates after verification and required reference review.

## Scientific task

Read `results.md`, `results/bank71.json`, the plan-QA receipt, Experiment 76's bounded redundancy audit, and Experiments 79–81. The later banks do not close the original gate: only `8` and `1` task IDs overlap the newer banks respectively, and compared candidate/gold specification strings differ.

1. Write a prospective amendment before changing any analysis or label. Preserve original rows, labels, prompts, and hashes.
2. For every original `subtle_incomplete` row, record one of these outcomes with evidence:
   - a checked wrong program that satisfies the retained specification while violating gold at a concrete input;
   - a checked proof that the omitted obligation is redundant, with the exact statement and allowed axioms;
   - `UNRESOLVED`, in which case the row cannot count as validated and affected claims must be narrowed.
3. Do not infer semantic non-redundancy from bounded tactic failure. Do not silently relabel or delete inconvenient rows.
4. Recompute H71a against both the constant and edit-similarity baselines and H71c on the validated tasks, using task-clustered uncertainty and Holm correction. Report original-label and validated-label analyses separately.
5. Use existing artifacts and local Lean/deterministic checks first. If wrong-program construction genuinely needs model calls, document the exact model, batch, purpose, and cap and stop that portion for coordinator routing; continue all independent deterministic work.

## Deliverables

- Prospective `AMENDMENT_02_LABEL_VALIDATION_12-25-2026.md`.
- `scripts/validate_labels71.py` and `results/label_validation71.json` with one record per original row, input/output witnesses or proof receipts, Lean version, axioms, and source hashes.
- Updated Experiment 71 `results.md` with per-row coverage, validated denominators, both baseline comparisons, uncertainty, and unresolved limitations.
- `CKPT_exp71_labels.md` with Goal, What ran, Results, Stuck / blocked, Next steps, Brando to-do, and Log.
- Exact reproduction commands and outcomes. Benchmark-reference edits remain unlanded until strongest Claude and Codex acceptance is recorded under Rule 43.

Create the experiment's root `results.md` **at launch**, with `**Status:** RUNNING (started <ts>)`, and **update it every time a meaningful result lands** — a phase completing, a gate producing counts, a tier table, a score — then commit and push that update. Each revision carries `**Last updated:** <ts>`, a phase table (`DONE` / `IN PROGRESS` / `PENDING`) and the numbers obtained so far, and it closes with a `**TLDR-end:**` carrying Hard Rule 4's `[proj: task]` tag, with no opening `**TLDR-start:**` or `**TLDR:**`.

You cannot push from the detached worktree; the coordinator mirrors each meaningful update into the campaign ledger. Keep public outputs free of credentials, sealed data, and rater-level rows. No paid API, new account, top-up, outward contact, or sealed Wave-2 access is authorized.

First inspection command: `python3 -c "import json; from pathlib import Path; d=json.loads(Path('results/bank71.json').read_text()); print(type(d).__name__, len(d) if hasattr(d, '__len__') else 'n/a')"` from the Experiment 71 folder.

TL;DR: This runbook validates Experiment 71's original labels row by row and recomputes only supported claims. It uses the attached Vibe runtime and local Lean/deterministic tools, and outputs per-row receipts, results, and a checkpoint for coordinator and reference review.
