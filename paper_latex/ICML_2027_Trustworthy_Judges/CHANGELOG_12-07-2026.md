# Changelog 12-07-2026: scope the ICML 2027 paper to the evidence of Experiments 38 to 52

Every number below was checked against the named `experiments/<n>_*/results.md`. Nothing was run; no results file was touched. Build: `./build.sh`, no undefined references or citations, 23 pages.

## Claims changed (old -> new)
| Where | Old | New | Source |
| --- | --- | --- | --- |
| Abstract, intro | Claims ended at the 20-task judge and the 445-rating candidate | Scoped to what survived 38-52: candidate-fsc-v1 beats the set-aware constant (RPS 0.0684 vs 0.1186, paired -0.0502 [-0.0726,-0.0290], CE 1.003 vs 1.308, TVD 0.345 vs 0.492) on the opened 445-rating panel, labelled diagnostic, stacker fitted on that panel | Exps 40, 42 |
| Abstract, 5.6 | (absent) | Shuffle controls pass; no single input or family carries it; structural counts alone do not beat the constant (-0.0152 [-0.0378,+0.0058]); binary set identity alone reproduces 85.9% of pooled Spearman | Exps 40, 42, 35 |
| Abstract, 5.6 | (absent) | Cheap proxy FAILED: paired RPS -0.0109 [-0.0424,+0.0226] on 20 test tasks, underpowered (frontier F8 -0.0351 [-0.0764,+0.0020]) | Exp 43 |
| Abstract, 5.6 | (absent) | Task count, not raters per artifact, is the bottleneck: 28.7% narrower from 10 to 25 tasks; 0.13% from 2 to 4 ratings; the Exp 41 FAIL is a threshold miss (0.7131 vs 0.70) | Exp 41 |
| Abstract, 5.6 | "pre-registered or dated" experiments | Provenance stated honestly: git shows pre-registration before scoring only for Exps 49, 50, 51; 38-47 are from one bulk snapshot; Exp 52 shares a commit with its results; 38-45 had one light review (appendix I) | digest of git history |
| Abstract, 5.6 | Same-harness rerun implied bias persists for both judges | Opus +0.50 [+0.19,+0.84]; Astra +0.41 [-0.02,+0.82] (FAIL by a threshold crossing); open-weight arms overscore as point estimates; Exp 45's "all five families" overreaches for Astra's CLI interval | Exps 38, 45 |
| 5.7 (new) | (absent) | Zero-fit frontier judges vs human ratings: Argon, Opus, ensemble beat the constant (paired RPS -0.040 to -0.042); Astra does not (-0.017 [-0.046,+0.012]); none within the +0.01 margin of a held-out human; not blind | Exp 50 Stage A |
| 5.8 (new) | (absent) | Seeded defects: only Astra covers the 314-spec bank; M2 inconclusive (186/188, 0/100); M1 fails (60/100 rewrites flagged); edit-similarity baseline has AUROC 1.000 on three families; no judge certified | Exp 51 |
| 5.9 (new) | (absent) | Correlation is blind to offset and scale: Lean proof; r 0.5-0.6 with under-grading of 0.7-1.7 points on SummEval and HANNA | Exp 52 |
| 5.10 (was the Lean section) | Lean admission as validation target | Rescoped as OFF TARGET: judges beat the constant on admission but call 16%-24% of Lean-rejected files admitted vs a 5% bar; Set B range fixed to -0.026 to -0.062 for the frontier arms, -0.067 for the ensemble; Exp 46 protocol changes, generator/judge vendor overlap and Kimi/GLM incompleteness disclosed; clean compilation degenerate (1/99) | Exps 44, 46, 47, 49 |
| Terminology | "Edit distance, calib." | "Edit distance, fitted" (calibrated only with a reported reliability diagnostic) | house terminology |
| Data, intro | One 247-rating figure | Each result names its freeze (247 at 11-24, 250/251/254, 445 or 449 pooled); Exp 25 sentences kept at 247/442 because that is their snapshot | Exps 25, 27 |
| Limitations, conclusion | 50-task candidate sentence only | New limitation bullets (opened panel, provenance, Exp 50 not blind, Exp 51 certifies nothing, Lean off target, Exp 52 scope); conclusion extended | Exps 38-52 |
| Statements | Open-weight models absent from AI disclosure | Added Gemini 4 Carbon, Kimi K3, GLM 5.3, DeepSeek V4.1 Flash; reproducibility notes provenance and Exp 52 data fetch | Exps 45, 51 |
| Appendix | Harness table ended at Exps 28-37 | Added harness rows for 38-52, traceability rows, provenance table (I), diagnostic tables (J: Exps 38/45, 40/42, 41, 43), Exp 52 table (K); de-identified "Stanford Claude plan" and "skampere1" | Exps 38-52 |

## Index
`experiments/README.md`: added rows for Exps 46, 47, 50, 52; replaced the stale Exp 38 row ("Stage 2 execution pending") with its result; extended the TLDR.

## Discrepancies and open issues
- The brief gave the candidate-fsc-v1 paired RPS interval as [-0.0727,-0.0299]; no results file has it. Exps 40, 42, 43 print [-0.0726,-0.0290], which is used.
- Exp 50 reports the constant at RPS 0.0886 (item histograms) where Exp 40 prints 0.1186 (rating level); the difference of 0.030 is the within-item term, now stated in 5.7.
- Exp 51's folder number collides with the earlier reservation of "Exp 52" for the natural-spec study (NOT_BUILT); the repo's Exp 52 is the correlation study.
- Main text now runs to page 14 against the 7 pages that README_11-24-2026.md assumed: Brando to decide what moves to the appendix.
- AAAI and TMLR folders untouched. Neither carries the Exp 25-52 evidence (AAAI legacy evidence and the TMLR audit of an earlier GPT-5.3-Codex judge predate it); the TMLR bias of -0.825 is for that judge and is not in conflict with the +0.4 to +0.6 overscoring of the later H2 judges.
- Not verifiable here: bootstrap intervals (copied from the results files, not re-bootstrapped), the Lean build of Exp 52, the Exp 52 raw data (fetched, not committed), and git order of Exps 38-47.
