# Slim's prover-equivalence report and the frontier FSC candidate (11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/results.md>

**TLDR:** The hypothesis that this run reproduced Slim Barkallah's prover-equivalence result with frontier models is **false**. Nothing new was proved, and no frontier judge scored the 41 EasySet files. The human-rating candidate is a different target.

**As of:** 11-29-2026. $0. No new model call. No Lean binary. No frontier API credential in the environment. PDF text extracted with pypdf 7.2.0 from `sources/autumn_Research_2025-2.pdf`.

Google Doc: <https://docs.google.com/document/d/1021Vo_gBNvf2vl6ZmQxPc7P4KChwTjAQ3HCieWeVtK8/edit>

## Later check: exact archived plot series recovered

The limitations below describe the earlier environment, not the archive. A later repository-connector read recovered the literal judge CSV used by the archived plotting script and recomputed **Spearman 0.707 / Pearson 0.694** for the 11 compile-pass, positive-score files, and **Spearman 0.269 / Pearson 0.325** for all 41. This resolves the numerical replay of the archived plot, not the original API receipt, visual identity with PDF Figure 7, or the new frontier run. The ten-run sensitivity tables are different judge series. See the [updated provenance and replay instructions](https://github.com/brando90/trustworthy-theorem-judges/blob/009a49226ed096706c8c73c29607fe751a3abd03/experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/README.md).

## Verdicts

| Hypothesis | Verdict | Why |
| --- | --- | --- |
| A frontier-model rerun reproduced Slim's prover-equivalence / coverage result | **False** | Not executed. VeriBench at `3f62146e` returned HTTP 404. The per-file score table is not in this repository. No prover and no frontier API credential were available. |
| Slim's PDF states Aesop 8/41 nonzero, DeepSeek-Prover-V2-7B pass@8 17/41 nonzero, and Spearman 0.7 vs Claude Sonnet 4.5 after dropping Lean errors, on 41 EasySet files | **True as a reading of the PDF** | Re-extracted from Sections 3.1–3.2 and the Figure 7 caption. Not recomputed from the files. |
| The file-level Pearson/Spearman table already on `main` falsifies that 0.7 | **Not established** | That table is commit `e589ea3`. This run did not recompute it. An unreplicated note is not a falsification. |
| `candidate-fsc-v1` is a reproduction of Slim's judge | **False** | It forecasts human ratings 0–5 from cached H2/H4 scores. Slim's score is a proved two-direction match rate. The targets differ. |
| Proper scores of that candidate beat the set-aware constant on the opened 50-task panel | **True, and it is not Slim's result** | Experiment 29 receipt, refit maximum absolute difference 0. See that experiment. Trustworthiness is a separate, false claim (experiment 32 and the ICML draft). |

## What the PDF says, and what it does not say

Definition 2.1: theorems A and B are equivalent if and only if there are proofs of both directions. The methods formula is the percentage of theorems in file A with an equivalent theorem in file B. The judge prompt in Appendix A says 1.0 means every gold theorem has an equivalent agent theorem. The PDF does not reconcile those two denominators. This run does not pick one.

Prover settings stated in the PDF: DeepSeek-Prover-V2-7B, pass@8, temperature 1, top-p 0.95. Aesop is the other prover. The LLM judge named in Section 3.2 is Claude Sonnet 4.5. The set is 41 EasySet files. Spearman 0.7 is stated for the slice that excludes Lean errors. The PDF does not give the size of that slice, a confidence interval, Pearson correlation, or a per-file table.

Failure mode the PDF already names: a prover can "succeed" by reproving a trivial target without using the other theorem. Figure 8 is that failure. A checked proof is not, by itself, evidence of candidate coverage.

## What this run did not do

- Did not call GPT-6 Astra, Claude Opus or Fable, Gemini Argon, or any other frontier judge on the 41 files.
- Did not run Lean, Pantograph, Aesop, or DeepSeek-Prover.
- Did not recompute the commit-`e589ea3` correlations (Sonnet 4.5 all-41 Spearman −0.022; Brando-prompt compile-and-positive Spearman 0.718; and the other three cells).
- Did not treat archived experiments 03, 04, and 05 as this reproduction. Those forecast bounded prover acceptance with Brier loss. That is a third target, not theorem-equivalence correlation and not the human rating distribution.

## Separate human-rating numbers, not a Slim reproduction

`candidate-fsc-v1` (experiment 29) on 175 artifacts, 50 tasks, 445 ratings: RPS 0.0684 versus 0.1186 for the fold-wise set-aware constant, paired −0.0502 [−0.0726, −0.0290]. Features are cached frontier scores. No new frontier call was made to produce that line. It does not answer whether a frontier judge matches DeepSeek equivalence scores.

**TLDR-end:** [ttj: slim frontier reproduction] The frontier reproduction is false because it was not run. The PDF's 8/41, 17/41, and Spearman 0.7 were re-read and not recomputed. The human-rating candidate is a different question.
