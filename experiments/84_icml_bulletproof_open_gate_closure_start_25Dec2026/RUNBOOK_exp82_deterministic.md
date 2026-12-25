# Experiment 82 deterministic full-artifact revalidation runbook

**TLDR:** Revalidate the saved Experiment 82 flags against complete wild Lean artifacts and trusted executable oracles where safe, without new model calls, and preserve the original amended-proxy null results and all limitations.

## Assignment

Work only in the assigned detached `exp82` worktree. Read the repository `AGENTS.md`, the campaign `DISPATCH_MANIFEST.md`, this runbook, and `INPUT_HASHES_exp82.sha256`. Verify the actual HEAD and every listed hash, then record that acknowledgement, your actual runtime model and effort, and your first useful action in `experiments/82_wild_agent_artifacts_witness_audit_and_human_rating_bridge_start_25Dec2026/CKPT_exp82_revalidation.md` before meaningful execution.

Own only the Experiment 82 folder and your worker-specific campaign files. Do not edit the canonical checkout, shared `experiments/README.md`, `paper_latex/`, other experiments, or another owner's files. Do not push or contact anyone. Do not open sealed Wave-2 data, collect new human ratings, or alter frozen prompts, labels, predictions, or human-rating rows.

This is a deterministic sensitivity analysis of existing artifacts and saved predictions. **No new model calls, paid API, account creation, or credit purchase are authorized** because the route and cap for a new original-protocol model run have not been verified. No new model run is needed for this assignment.

## Scientific task

Read `PREREG.md`, `AMENDMENT_01.md`, `results.md`, the deterministic scripts, `results/wild_slice32.json`, `results/stageA_wild100_audit.json`, `results/summary82.json`, and all three saved `results/preds82_*.jsonl` files.

1. Write `AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md` before new analysis. Keep the original preregistration, the amended structural-plus-literal proxy, and this new post-run sensitivity analysis separate. Do not rewrite history or relabel inconvenient rows.
2. Recompute structural features on the complete, untruncated Lean text for every saved slice artifact. Compare them with the recorded truncated-input audit and report exact file/theorem denominators, including the previously reported `29/32` truncated files and `313/830` omitted theorems. Do not treat a structural scan as a Lean kernel proof.
3. Validate saved witness fields deterministically. Parse literal test arguments with a safe parser; never execute arbitrary model-generated code. If a trusted `source.py` oracle can be called safely, use an isolated subprocess with a timeout, no network, valid preconditions, and a recorded exit status. Check named property/theorem symbols against the full Lean text. Mark unsafe, missing, or unverifiable certificates `UNRESOLVED`; do not convert syntax validity into executable or kernel verification.
4. Recompute H82a and H82b only as a clearly labeled post-run sensitivity analysis of the saved predictions. Preserve the landed amended-proxy outcomes (`H82a` and `H82b` `NOT_CONFIRMED`) and the limitations: only `4/16` same-task controls, stratification on the human rating, and the original truncation. Do not impute missing values or claim the original executable-certificate hypotheses are closed.
5. Report exact denominators, splits, model/harness identities from the saved receipts, uncertainty with the resampling unit, and every negative or inconclusive result. If task-clustered uncertainty is not identifiable from the saved data, mark it unavailable rather than inventing it.

## Deliverables

- Prospective `AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md`.
- A deterministic `scripts/revalidate82.py` and complete JSON receipts under Experiment 82 `results/`, with input/script hashes and exact reproduction commands.
- Updated Experiment 82 `results.md` with a live phase table, full-artifact counts, original versus sensitivity verdicts, and limitations.
- `CKPT_exp82_revalidation.md` with Goal, What ran, Results, Stuck / blocked, Next steps, Brando to-do, and Log.
- Public files must contain no local absolute paths, private session identifiers, account details, credentials, sealed data, or rater-level rows. Keep any detailed private recovery notes outside the repository.

Update the experiment's root `results.md` at launch and every meaningful result with `**Status:** RUNNING (started <ts>)`, `**Last updated:** <ts>`, a phase table, and a closing `**TLDR-end:** [trustworthy-theorem-judges: Experiment 82 revalidation]` tag. Do not add an opening TLDR-start to that ledger.

First inspection command from the Experiment 82 folder:

```bash
python3 -c "import json; from pathlib import Path; p=Path('results/preds82_claude-opus-5-5.jsonl'); rows=[json.loads(x) for x in p.read_text().splitlines() if x.strip()]; print('rows',len(rows),'keys',sorted(rows[0]) if rows else [])"
```

TL;DR: This worker uses the attached Vibe runtime and local deterministic Python only to revalidate saved Experiment 82 evidence on full artifacts. It outputs a prospective amendment, safe verification receipts, a live results ledger, and a resumable checkpoint without new model calls or sealed-data access.
