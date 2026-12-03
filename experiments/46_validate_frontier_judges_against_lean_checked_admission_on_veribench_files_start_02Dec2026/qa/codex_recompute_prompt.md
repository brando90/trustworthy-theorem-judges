You are an independent auditor. Do NOT read or import any file under scripts/ of the experiment folder below (in particular not analyze.py, judge.py, common46.py). Write your own Python script from scratch in /lfs/skampere1/0/brando9/grok_ttj/qa46/codex_work/ and run it with /lfs/skampere1/0/brando9/grok_ttj/venv/bin/python. Do not modify anything in the experiment folder.

Experiment folder (read-only): /lfs/skampere1/0/brando9/grok_ttj/trustworthy-theorem-judges/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026
Read PREREG.md, AMENDMENT_01_12-02-2026.md and AMENDMENT_02_12-02-2026.md there for definitions.

Data:
- Ground truth: results/lean_A.csv and results/lean_B.csv (one row per item; column `item`; the primary target Y_admit is column `passes_gate_kernel` (truthy = 1), the secondary target Y_compile is column `compiles`). Inspect the headers yourself.
- Task of an item: item ids look like `A__<task>__<condition>` or `B__<task>__<generator>`; the task is the middle field.
- Judge replies: results/judge_raw_v2/<arm_slug>/<item>.txt, where the reply contains a JSON object with keys p_compiles, p_admitted, fsc_probs. Parse the LAST JSON object containing "p_admitted" in the text. If no parse, count the item as unparsed.
- Arms to audit: gpt_6_astra, gpt_6_1_sol, claude_opus_5_5 (all complete).

Compute, for each arm, on ALL items of A and B pooled (target Y_admit), and separately Set A only and Set B only:
1. Number of items, number parsed.
2. Binary RPS = mean (p - y)^2 with p clipped to [0.001, 0.999]; CE = mean -[y log p + (1-y) log(1-p)]; TVD = mean |p - y|.
3. The set-aware fold-wise constant: fold of a task = int(sha256(task.encode()).hexdigest(), 16) % 5; for an item in fold f and set s, the constant is the mean of y over items of set s whose task is NOT in fold f. Clip the same way. Compute its RPS, CE, TVD.
4. delta = judge minus constant for each metric, with a paired task-cluster bootstrap: 10,000 draws, numpy default_rng(20261127), resample tasks (pooled over both sets: a task id is set-prefixed, e.g. A__W7_083 and B__T00 are different tasks) with replacement, take all items of the drawn tasks, mean of per-item differences; report the 2.5 and 97.5 percentiles.
5. False-admit rate among y=0 items and false-reject rate among y=1 items at threshold p >= 0.5.
6. AUROC.

Then compare your numbers with /tmp/grok46smoke/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/results/table_46.csv rows H1_admit_pooled, H3_admit_setB, admit_setA for those three arms (columns RPS, dRPS, dRPS_lo, dRPS_hi, CE, dCE, TVD, dTVD, AUROC). Point estimates should agree to 4 decimals; CI endpoints within 0.003 (different bootstrap code). Bootstrap details may legitimately differ, so describe any difference in resampling.

Write /lfs/skampere1/0/brando9/grok_ttj/qa46/codex_recompute_report.md: a table of your numbers vs theirs, every disagreement larger than the tolerance with a diagnosis, and a final line MATCH or MISMATCH. Be terse and exact.
