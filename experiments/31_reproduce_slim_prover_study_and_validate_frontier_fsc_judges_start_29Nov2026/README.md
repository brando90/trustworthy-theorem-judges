# Reproduce Slim Barkallah’s prover study and validate frontier FSC judges

**Status:** 11-29-2026. The report PDF was re-extracted. The file-level correlation table below was not recomputed here. No new frontier, prover or Lean call. The human-rating proper-score candidate is experiment 29's `candidate-fsc-v1`, a different target. Full record: [results.md](results.md).

**TLDR:** Reproduce the old theorem-equivalence result on its own terms. Then test whether checked directional coverage improves a frontier judge’s prediction of human FSC ratings. Neither a prover timeout nor correlation with a prover is a human ground-truth label.

## 1. What the historical run measured

Slim Barkallah’s *Prover-Based Equivalence Analysis of Lean Theorems* (autumn 2025 independent study, Sections 2–3 and Appendix A) compared theorems using proofs in both directions: for a candidate proposition A and a reference proposition B, try to prove A ↔ B. The report describes the fraction of reference theorems with a match; the archived numerical score used in the replay divides proved equivalences by the number of candidate × reference theorem pairs. These denominators answer different questions. Do not silently substitute one for the other.

The archive contains 41 historical EasySet files. The PDF states that DeepSeek-Prover-V2-7B pass@8 gave a nonzero score on 17/41 files and Aesop on 8/41, and that Spearman correlation with Claude Sonnet 4.5 was 0.7 after excluding Lean errors. Those three statements were re-read from the PDF on 11-29-2026. The file-level table below was **not** recomputed in this environment: `brando90/veribench` at the cited revision returned HTTP 404, and the per-file scores are not in this repository. The table remains the note from commit `e589ea3`. It is not a new measurement, and it is not a falsification of the PDF's 0.7. A nonzero score does not establish that all intended obligations were covered. The 11/41 compile count in that earlier note was also not recomputed here.

| Archived judge | Slice | Files | Pearson | Spearman |
| --- | --- | ---: | ---: | ---: |
| Claude Sonnet 4.5 | all | 41 | 0.026 | -0.022 |
| Claude Sonnet 4.5 | compile and positive | 11 | 0.308 | 0.019 |
| Brando-prompt archive | all | 41 | -0.098 | -0.251 |
| Brando-prompt archive | compile and positive | 11 | 0.688 | 0.718 |

**Do not read the paragraph that used to follow this table as a result of this run.** Commit `e589ea3` said the ~0.7 figure matched the Brando-prompt folder on the compile-and-positive subset (Spearman 0.718) and not the Sonnet 4.5 folder or the all-41 slice. That claim was not rerun on 11-29-2026. Until the script below is run again, the PDF's Spearman 0.7 stays an unreplicated report statement, and the table stays an unreplicated note.

### Replay instructions

In an authorized VeriBench checkout, use detached revision `3f62146ef7dbbec57afcee8307fe7a51b6ce2e36` and run the existing standard-library script from its root:

```bash
python3 experiments/117_fsc_judge_vs_prover_entailment_correlation_75_human_rated_items/scripts/phase0_slim_archive_reanalysis.py
```

The script writes its Markdown report next to the historical experiment. The underlying archive is [Experiment 24][archive]. Keep written outputs in a disposable worktree if reproducing it locally; do not change its pinned inputs. The [source archive](sources/README.md) includes the original report PDF, the shared abstract export, and the email correspondence.

## 2. Frontier study: separate three questions

| Arm | Fixed target | What varies | Primary readout |
| --- | --- | --- | --- |
| Historical replication | Archived all-pair equivalence fraction on all 41 EasySet files | Replace only the judge: Claude Opus/Fable, GPT‑6 Astra and Gemini Argon, subject to approved access; same prompt, file views, scoring range and ten independent repeats | Paired file-level Spearman with bootstrap interval and historical judge comparisons. Pearson, Kendall τ-b, absolute difference and missingness are secondary. |
| Formal coverage audit | Whether the **candidate specification implies every required gold obligation**, possibly jointly across candidate statements | Historical proof method versus a strict statement-only Lean checker, fixed search budgets; separate verification status from search success | Per-obligation checked / refuted / unresolved fractions, task-level counts and coverage at each status. Report a checked lower bound and the unresolved mass; do not turn unresolved into a negative label. |
| Human FSC validation | Distribution over human artifact ratings 0–5, conditional on the rubric and artifacts | Fixed Exp 28 H4 baseline versus the same judge with structured Lean evidence versus a matched evidence-masked control; include the strongest previously fixed human-FSC baseline and a fit-only constant | Paired normalized RPS difference, averaged first within artifact then across artifacts; task-clustered 95% intervals. Also report CE, TVD, expected-score MAE and signed bias, ICC(A,1), and Spearman. |

**Do not confound stronger judge with stronger prover.** In historical replication hold the archived prover scores fixed. Any modernized proof-search run is a separate factor and must preserve proof budget and checker settings across compared models. Label forecasts of bounded prover success separately from human ratings; if evaluated, use Brier loss against the explicitly defined protocol outcome. A failed search may be a 0 for “accepted within budget,” never for “the implication is false.”

## 3. Preflight and decision gates

1. **Freeze provenance.** Pin full historical file IDs/hash, two file views, exact legacy prompt/plot provenance, archive CSVs and tie handling. For current FSC use the published `veribench@1.3` release (896 tasks; not the caller-docstring preview) and snapshot source, gold, candidate, statement-only view, manifest, fixed rubric, reference-validity status, Lean toolchain and judge/harness/effort/seed. Read the current release section before launch. The 175 artifacts and 445 ratings from [Exp 28][exp28] are already exposed: they are development data, not a fresh test. Freeze disjoint task-family, solver and rater groups for a future evaluation under Exp 02; if crossings are scarce, declare what is and is not held out before collecting. Preserve rater identities only in their authorized location.
2. **Start with ten development/control pairs.** Inspect one full input-to-score trace against the human rubric; verify no truncation or proof-body leakage. Use exact copy, benign rename, alternate decomposition, missing conjunct, wrong direction, overly strong precondition, vacuity, swapped task and a source/evidence-mismatch control. Copies and checked equivalent rewrites should not score lower; omitted or contradicted obligations should; a timeout must remain unknown. Fix prompts/checker on development only. Stop if a positive control is accepted using a forbidden dependency or if a negative control is certified.
3. **Require evidence of coverage, not just the existence of a Lean proof.** Use candidate statements as explicit local hypotheses, audit transitive dependencies for admitted facts/reference theorem leakage, and check a candidate-free baseline. A proof that succeeds without candidate assumptions, such as independently reproving both sides of an arithmetic equivalence, is not evidence of candidate coverage. Quarantine trivial/invalid reference obligations, mismatched contexts or unsafe adapters; preserve denominators and report the results separately. A true equivalence test requires both audited directions; FSC requires candidate → gold, not gold → candidate.
4. **Test whether evidence helps, not merely whether it is persuasive.** Hold prompt, displays, item set and model fixed inside pairs; balance solver and judge families; measure same-reference repeat noise. Test a verified equivalent substitute against canonical gold, and score incomplete candidates as well as unanimous fives. In [anchoring Exp 04][anchoring], each frontier judge downgraded 14/30 when substituting a human-unanimous peer for the exact candidate; mutual coverage was not established. That is a reason to audit references and include the evidence-masked control, not a result on pure form bias. Match Exp 28’s no-DT evaluation in the historical-comparability arm; use DT/reference validity strata only in a separately labeled extension.
5. **Freeze one candidate judge before touching the new human test.** Select on validation RPS, never test correlation. Declare success only if the task-clustered paired RPS interval is below zero versus both the fit-only constant and the fixed same-model H4 baseline on the sealed test, with no material increase in predefined high-confidence false passes on missing/contradicted obligations or instability on verified-equivalent controls. Fix exact thresholds, resource caps and minimum coverage before any measured run. If these gates are open, report “promising” or “unresolved,” not “trustworthy.”

**Execution order:** Recover figure provenance and replay the archived controls; run the small frontier replication preflight on an approved subscription route; freeze and launch the all-41 replication; only then validate a proof-assisted FSC candidate against new human ratings. No paid API or new rating outreach is part of this packet. This project owns the human judge; VeriBench owns the actual Lean coverage checker.

[archive]: https://github.com/brando90/veribench/tree/3f62146ef7dbbec57afcee8307fe7a51b6ce2e36/research_archive/experiments/24_correctness_simple_atp
[reanalysis]: https://github.com/brando90/veribench/blob/3f62146ef7dbbec57afcee8307fe7a51b6ce2e36/experiments/117_fsc_judge_vs_prover_entailment_correlation_75_human_rated_items/results/phase0_slim_archive_reanalysis.md
[exp28]: ../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/README.md
[anchoring]: https://github.com/brando90/judge-reference-anchoring/blob/c90a0d45c10c543950438d79350e5063871831fe/experiments/04_vb_fsc_human_rated_frontier_anchoring_start_29Nov2026/results.md

**TLDR-end:** [ttj: slim frontier reproduction] The frontier reproduction is false because it was not run. The PDF's 8/41, 17/41, and Spearman 0.7 were re-read and not recomputed. The older file-level table was not rerun, so it does not falsify that 0.7.
