# Input state: brando90/trustworthy-theorem-judges (read-only study, AT-3760)

Repo: /var/lib/agent/scratch/AT-3760/repo, branch main, HEAD 0eacee0 (2026-12-01). Nothing was edited or committed.
Paths below are relative to the repo root; "E26" = experiments/26_how_new_and_old_human_ratings_fix_06_08_08_and_expand_5metric_eval_start_24Nov2026, and so on by number.
Roster IDs only (T05, T08 ...), no names. ub9sc / ub9 = Brando's assistant ultimate_brando9.
Not verifiable from here: ~/agents-config (absent, so INDEX_RULES.md unread) and every ssh host (skampere*, mercury2); lane facts below come from repo text only.

## 0. Answer to item 2 in one paragraph (what Exp 25 and 26 actually say)

- Interpretation mismatch to flag: in the repo "0.6 / 0.8 / 0.8" is the Exp-22 selected old judge's Spearman on train/val/test = 0.6400 / 0.8800 / 0.8257 on 10/5/10 tasks (E26 RESULTS_old_and_new...11-24-2026.md line 18; docs/EXAMINER_NOTE_11-25-2026.md line 6). It is a judge-vs-human split correlation, not an old-vs-new rater correlation.
- The repo's answer is that new plus old human data do NOT remove the issue. They (a) tighten the evaluation and (b) show correlation was the wrong yardstick. At the same time that judge is no better than a constant: test RPS 0.1954 vs 0.1836 (paired +0.0118 [-0.0898, +0.1085]), and 55.04% of its test MSE is a +0.1811 leniency bias (E26 line 18).
- (a) Going from 10 to 25 tasks shrinks task-bootstrap half-widths to 0.65x (RPS), 0.68x (Spearman), 0.48x (Pearson) (E26 line 19). Pooling 50 tasks gives RPS interval widths 0.60x (Astra) / 0.64x (Opus) of old-only (E25 RESULTS.md lines 27, 66).
- (b) Naive pooling creates a Simpson-style artifact: human means 0.5253 (old) vs 0.9143 (new), gap +0.3890; two per-cohort CONSTANT forecasts alone give pooled Pearson 0.6557 [0.5046, 0.7850], Spearman 0.6594 (E26 line 21). A set-only forecast already reaches test Spearman 0.75 (E27 RESULTS_11-24-2026.md line 29) and 0.78 (RESULTS_11-30-2026.md line 21).
- Remedy used in the repo: set-aware constant plus RPS/CE/TVD with task-cluster bootstrap. Against it neither frontier judge is clearly better (Astra +0.002 [-0.030, +0.036]; Opus -0.018 [-0.048, +0.013]; E25 RESULTS.md line 32) and both overscore old items by about half a point (+0.51, +0.56; lines 32-33, 61).
- On the new set the correlation tools break: 73% (180/247) of ratings are 5, 91.5% are >=4; for rater T06 (16 all-5 items) Spearman/Pearson/Kendall are undefined while RPS and TVD stay finite (E26 lines 20, 65).

## 1. Repo rules that bind experiments (AGENTS.md; CLAUDE.md is byte-identical, line 13)

| Rule | Source |
| --- | --- |
| No branches, no PRs; commit and push straight to main; leftover branch -> merge, delete, no force-push; do not edit .gitignore unless Brando asks (11-16-2026) | AGENTS.md lines 19-25 |
| Frontier models only: Claude Fable 5.1 or Opus 5.5, GPT-6 Astra, Gemini 4 Argon where a free route exists. No older Claude, no small models for rating packets, simulated raters or judge runs. Older outputs stay labeled history | AGENTS.md line 15-17 |
| Every result names its harness and model. No paid API without Brando's yes | AGENTS.md line 17 |
| Folder naming `experiments/NN_<what_is_predicted_compared_or_collected>_<setup>_start_DDMonYYYY/`, plain words, stable number, counts that distinguish the study; README title and index row must say the same; duplicate number -> keep the one on main, renumber the new one | AGENTS.md lines 21, 105-109 (folders 25-34 follow this) |
| Every result needs `results.md` (plus a `latex/results/NN_<slug>.tex` fragment, rebuild `latex/mega_tech_report.pdf` with agents-config build_mega_report.py, commit all to main; no rater names in .tex) | AGENTS.md line 23 |
| Metrics: RPS (normalized, averaged within artifact then equally over artifacts) primary; CE and TVD secondary/co-primary; Spearman, Pearson, ICC(A,1), signed bias (judge minus human) secondary; Brier only for the prover target. Every table in E25-E34 puts RPS, CE, TVD first | AGENTS.md lines 9, 31; E25 PREREG.md line 28 |
| Intervals: task-cluster bootstrap, 10,000 draws; seeds 20261124 (E25-27), 20261126 (E28), 20261127 (E29-34) | E27 RESULTS_11-30 line 9; E29 results.md line 19 |
| Split by task family, solver and rater; test ratings sealed during selection; record prior exposure, model/version, harness, effort, prompt, hashes. Strict T/A/H separation needs a prospective amendment | AGENTS.md lines 9, 32 |
| Pre-register before running (PREREG.md + FREEZE before test scoring); verdict vocabulary works / promising / not found (E27 PREREG); Trustworthy / Falsified / Promising_or_Incomplete for E33 | E27, E29, E33 PLAN lines 120-138 |
| Terms: "rating" = data, "rater" = person, "judge" = model; no certification claims from human agreement; descriptive names | AGENTS.md lines 83, 103 |
| Privacy: public repo; ratings tracked in experiments/09/.../ratings/; credentials and sealed test data never in Git; sealed Wave-2 stays sealed | AGENTS.md lines 25, 81 |
| Grid on plots: NOT written in this repo's AGENTS.md/README/experiments README (grep for "grid" finds only plotting code, e.g. slides/icml27_phd_defense_style/scripts/make_figures.py lines 77, 135, 325 using ax.grid). Presumably an agents-config rule I could not read; treat as binding anyway | gap |
| Start of each non-trivial task: git pull --ff-only ~/agents-config, read INDEX_RULES.md (clone brando90/agents-config if absent) | AGENTS.md line 13 |

## 2. Claims table (paper_latex/ICML_2027_Trustworthy_Judges, compared with experiment files)

Paper uses 247 new ratings (05_data.tex lines 13, 24-26). Repo later rows: 250 (E28/E29/E30, 11-26/27), 254 (E27 re-score 11-30), 251 on Exp 09 README line 38 (11-29 13:56 PST). These counts are all from different read times, not errors.

| Claim | Exp | Number (source) | Status |
| --- | --- | --- | --- |
| High Spearman, no gain over constant: Spearman 0.64/0.88/0.83; test RPS 0.195 vs constant 0.184, paired +0.012 [-0.090, +0.109]; 55% of test squared error is bias +0.18 | E22 | E26 line 18; paper 01_abstract.tex line 7 | Done; no better than constant (wording fixed: README.md lines 42-54) |
| Cross-entropy-fitted mixtures beat Pearson-fitted on CE and TVD, tie on RPS, lose on correlation (1,000 splits) | E21/E22 | paper 02_introduction.tex line 28; README.md line 49 | Done; ties on RPS. E21 spent $20.51 (results.md line 119) |
| Pooling narrows RPS interval to 0.60x / 0.64x; set-aware differences +0.002 / -0.018 | E25 | E25 RESULTS.md lines 27, 32 | Done; evaluation yes, judge no (decision rule a/b/c met, line 70). QA by one model family only (line 80) |
| Pooled constant poor baseline: Astra -0.044, Opus -0.064 vs pooled constant but +0.002/-0.018 vs set-aware | E25 | RESULTS.md line 35 | Done |
| Pooled Pearson 0.6557 / Spearman 0.6594 from constants alone | E26 | RESULTS...md line 21 | Done, retrospective only |
| Human ceiling: split-half RPS 0.128 old / 0.062 new, Spearman-Brown 0.904 / 0.875 | E25 | RESULTS.md lines 39-42 | Done on 2.5 raters per artifact |
| Earlier panel (24 series) none beats constant after calibration; 17 of 24 reference mismatch | cert-judge carryover | paper 07 line 17; E26 line 27 | Historical; paper itself notes 24 vs 20 count not reconciled |
| Frozen judge F8: RPS 0.075 vs 0.110, CE 0.97 vs 1.19, TVD 0.35 vs 0.48; paired RPS -0.035 [-0.076, +0.002] | E27 | RESULTS_11-24 lines 19-29 | PROMISING, not works (misses by 0.002). Re-score at 254 ratings: 0.0740 vs 0.1084, -0.0344 [-0.0755, +0.0029] (RESULTS_11-30 lines 3, 17-30); verdict unchanged |
| Frozen judge vs earlier H2: -0.025 [-0.049, -0.005] | E27 | RESULTS_11-24 line 3 | Done (interval excludes 0) |
| Multi-family H4 head G9 on 20 test tasks: 0.0729 vs 0.1088, -0.0360 [-0.0746, +0.0011] | E28 | RESULTS_11-26 line 5 | Promising; NOT in the paper |
| 50-task H3-free nested head: RPS 0.0704 (winner), 0.0685 (all-frontier) vs 0.1186 constant | E28 | RESULTS_11-26 lines 17-19 | Clears constant; post-hoc (Amendment 2); NOT in the paper |
| Qwen3-4B LoRA: CE beats Pearson on both splits (p = 0.0002) | E28 | RESULTS_11-26 line 5 | Governance flag: small open-weight model run on mercury2 despite AGENTS.md line 17; reported separately (RESULTS line 22) |
| candidate-fsc-v1: RPS 0.0684 vs 0.1186, paired -0.0502 [-0.0726, -0.0290]; folds already opened | E29 | results.md lines 22-24; E34 results.md line 65 | TRUE vs constant; NOT trustworthy (reuse of opened folds). Registered 20-task head: not found (CE worse, unconverged, line 19) |
| Old-cohort bias +0.186 [-0.096, +0.442]: stable level bias FALSE; shift changes RPS 0.1031 -> 0.1007 | E32 | results.md lines 5, 16-17 | Hypothesis false; residual correlation with human mean -0.596 (line 18) |
| Frontier rerun of Slim 41-file prover-equivalence not executed | E31 | results.md line 5 | FALSE (not run); archived series 0.707/0.694 on 11 files, 0.269/0.325 on 41 (E33 PLAN line 35) |
| Extra ratings on the same 20 tasks do not push RPS upper bound below 0 (stays +0.002); crossing at 23 tasks (extrapolation only) | E30 | RESULTS.md lines 17, 62-66 | Planning figure, not power. E34: 80% power for 0.0351 effect = 51 families (results.md line 29) |
| Top-25 ranked new items are 21/61 fives vs 66/70 in bottom 25; new set 185/250 fives (74.0%) | E30 | RESULTS.md line 5 | Done; priority CSV exists |
| E34: h4_struct worse than candidate (+0.0059 [+0.0011, +0.0112]); FG8+thm_ratio beats FG8 (-0.0057) but not candidate (-0.0056 [-0.0151, +0.0030]) | E34 | results.md lines 82-102 | Diagnostic only (DEV_HISTORY_445) |
| Six-pillar trust plan (Targets A/B/C) | E33 | PLAN.md | PLAN only; zero runs (line 8) |
| Gaming/off-format Lean files score lower on VB256 | E23 | README.md; E34 results line 116 | STALLED_INCOMPLETE; results.md says RUNNING, stale since 11-19 |

Paper staleness: abstract/intro cover E22, E25, cert (E21), E27, E29/31/32 hypotheses; they omit E28 (multi-family head, LoRA), E30 (power), E34 (Phase 0), and the 11-30 re-score. paper_latex/.../README_11-24-2026.md still lists an E27 TODO that the abstract already satisfies; the remaining TODO is the AI disclosure statement.

## 3. Open weaknesses

A. The 0.6/0.8/0.8 issue (what a reviewer or examiner will push on)
1. Not "fixed" by data. Say so. The defensible answer is: correlation is blind to level; correct report is RPS/CE/TVD vs a set-aware constant with task-cluster intervals (paper 07 lines 32-39; docs/EXAMINER_NOTE lines 6, 43).
2. The new set cannot rescue correlation: Spearman split-half only 0.48 on new vs 0.83 old (E25 line 44); T06 correlations undefined (E26 line 20).
3. The best judge is still only "promising": paired RPS upper bound +0.0029 at 254 ratings, +0.0020 at 250 (E27 RESULTS_11-30 line 30; E30 line 15). Per-set the old test split has -0.045 [-0.129, +0.037] (RESULTS_11-30 line 38), i.e. the old cohort, where "0.6/0.8/0.8" lived, does not separate from the constant.
4. Both frontier judges overscore the old set ~0.5 points (E25 line 61); candidate bias +0.186 on old, -0.100 on new (E34 results.md lines 66-67); E32 says it is compression toward the middle, not a shift (residual vs human mean -0.596).

B. Ratings and raters (how little human data there is)
5. Old: 75 artifacts, 25 tasks, 195 ratings, a three-expert subset (paper 05_data.tex line 12); single-call claude-3-7-sonnet solver on 74/75 (E26 line 27); 17/25 gold references mismatched (E26 line 27).
6. New: 100 artifacts (25 tasks x 4 agents). 247 ratings at 11-24 from 5 raters (T05 100, T08 100, T12 30, T06 16, V04 1; E25 RESULTS.md line 83), 55 artifacts with exactly 2 ratings, 43 with 3, 2 with 4 (E26 line 65). 250 at 11-26/27, 254 at 11-30 00:44 PST (7 added, 7 edited; E27 RESULTS_11-30 line 3). Exp 09 README line 38 at 11-29 13:56: 251 of 3,300 scored across 7 active raters (T05 100, T08 100, T12 30, T06 16, V04 3, T10 1, V02 1). The 11-25 6 PM wave "did not land" (E27 RESULTS_11-30 line 3); the 12-03 wave is still pending. 32 raters have the packet; 33 sheets incl. A1 (A1 scored 0/100). T15 declined 11-25.
7. Concentration: two raters (T05, T08) contribute 200 of 251; T12's 30 and T06's 16 are the only others of size. Raters are not independent of each other (T05 and T08 give almost all the new data).
8. Ceiling: 73-74% of new ratings are 5 (185/250). Constant on new is almost "all 5", an easy bar (E25 line 63).
9. Attestation: of 250 rows, yes 118, partial 100 (all T08), blank 32 (30 from T12) (E29 results.md line 34). Historical AI use unknown.
10. Mixed harnesses: old judge calls via API/Vals gateway (Opus effort max); new via Codex CLI / Claude Code (Opus effort high). Not corrected (E25 lines 12-13, 73; paper 07 line 10).
11. Prior exposure: H2 prompt and demos were developed on the old set; old test tasks are not fresh (paper 07 line 12). DEV_HISTORY_445 is exhausted for confirmation: all 50 tasks and the cv5 folds have been scored (E34 results.md lines 15, 101).
12. Judge forecasts are 3-call sampled histograms, CE depends on the probability floor (paper 07 line 14). QA recomputations are single-family for E25 (E25 line 80) and, for E27, partly the same model that made H2 scores (paper 07 line 22).
13. Not done: no Lean proof check, no differential testing, no human-vs-judge by task family, no sealed Wave-2, no second model family on pooled numbers (paper 07 line 18; E33 PLAN line 8).
14. Repo hygiene: experiments/README.md omits E27 RESULTS_11-30-2026.md (index gap); E23 results.md still says RUNNING though E34 marks it STALLED_INCOMPLETE; E28 includes Qwen small-model results against AGENTS.md line 17 (flagged by E28 itself); E31 reports no Lean binary and no frontier API credential in its environment (results.md line 9).

## 4. What is running or unfinished

- Exp 09 rating collection: 251 of 3,300 scored at 11-29 13:56 PST (README line 38); 254 on re-read 11-30 00:44. Rater T30 sheet unreadable by public export (0/100, README line 77). Pending waves: 11-25 (did not land) and 12-03. Rating counts will change every number in paper sections exp25/27 (paper 07 line 7).
- E15 sizing: three open decisions are Brando's: claim (a/b/c), precision (+-0.02/0.01/0.005 RPS), workload cap (README lines 40-46). Middle-case power 13/49/234 tasks; 37 [3-155] for +-0.01 half-width (E34 results.md lines 25-29).
- E30: RPS upper bound stuck at +0.002 on the same 20 tasks; the only lever is more tasks (23 by extrapolation, 51 for 80% power). Next: rate top-25 priority items (results/next_ratings_priority_top25_11-27-2026.csv; needs raters).
- E33 plan: Phase 0 done by E34 (CPU, local, not pushed to a release). Phase 1 (judge hygiene: item091..item100 harness, agy_argon label_in_prompt>=0.99 repair, 10-pair control smoke, E31 Slim replication) needs new subscription model calls. Phase 2 (Exp 175 1,024-run Target B audit, Pillar 1C ablation, >=60 independent countermodels, freeze one judge SHA-256). Phase 3 sealed Wave-2 from 12-11-2026 onward, before 01-22-2027 ICML (PLAN.md lines 113-118).
- E34 gating item: a dated Wave-2 roster follow-on must list new T/A/H IDs and prove disjointness from DEV_HISTORY_445 before any packet is sent (E34 results.md lines 16-17). Wave-2 must exclude all Exp 09 roster IDs (PLAN.md line 71).
- E34 not done: no production candidate SHA-256, no single Wave-2 task count, no paid spend authorization, E23 not closed (results.md line 126).
- E23: VB256 rerun has no results/candidates in tree; the 11-19 checkpoint is stale (E34 results.md line 116).
- Paper: needs E28/E30/E34 and the 11-30 re-score added; AI disclosure statement TODO. Defense is 12-10-2026 (slides/phd_defense_midqa_backup5/README.md line 3; 17-slide deck, PPTX/PDF not in Git); ICML abstract 01-14-2027, full paper 01-22-2027 (slides/icml27_phd_defense_style/trustworthy-theorem-judges-slides.pptx.md line 448).

## 5. Candidate experiments N1..N5 (none starts a rater round except N5)

Common pins: ratings snapshot = DEV_HISTORY_445 (195 old + 250 new; files E28/data_11-26-2026/human_ratings_{old,new}_11-26-2026.csv, task_splits_11-26-2026.csv) and the 254-rating variant in E27/data_11-30-2026/. Forecasts to reuse, no refit: E29/candidate_judge_v1/per_artifact_predictions.csv (pin SHA-256 at start), E34/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv. Seed 20261127 + 10,000 task-cluster draws. New folder name per AGENTS.md rule, e.g. `35_..._start_01Dec2026`. Each needs PREREG.md committed before any run, results.md and the latex fragment. Because the 445 panel is "audit, diagnosis, planning" only (E34 amendment), all N1-N4 are diagnostic and must say they are not confirmation.

N1. Between-cohort versus within-cohort decomposition of pooled correlation (the direct defense answer)
- Question: how much of each judge's pooled Spearman/Pearson comes from set identity, and what is the within-set correlation with its interval?
- Hypotheses: H1 a set-only forecast reproduces >= 85% of pooled Spearman of candidate-fsc-v1 and F8; H2 within-set Spearman of candidate-fsc-v1 is positive with 95% task-cluster interval excluding 0 on both sets; H3 pooled rank-vs-set-aware RPS ordering of the judges is unchanged.
- Primary: RPS, CE, TVD vs set-aware constant (per set and pooled); secondary: pooled, within-set and set-only Spearman/Pearson, ICC(A,1), bias.
- Data: pins above; forecasts of candidate-fsc-v1, F8, H2 Astra/Opus.
- Pass/fail: PASS if H1 and H2 hold (supports "correlation = set gap"). If H2 fails, report "within-set correlation not shown", still not a judge failure. A pooled-correlation table is a descriptive deliverable.
- Cost: $0, CPU laptop, under 1 hour. No raters.

N2. Rater-disjoint diagnostic (H axis) using ratings already in hand
- Question: does the judge's advantage over the set-aware constant survive when the target is one rater's ratings at a time (T05 only, T08 only, others) and with raters T05/T08 held out versus the rest?
- Hypotheses: H1 RPS gain vs constant has the same sign for each of T05 and T08 (artifacts rated by both: 100); H2 judge-vs-single-rater RPS is within 0.02 of the human-vs-human RPS of the same pair (E26 lines 89-107: pair RPS 0.0760, T12-T05 0.0600, T12-T08 0.0467; LORO 0.0620).
- Primary: RPS, CE, TVD vs per-rater empirical histograms; secondary bias, Spearman (undefined for T06, skip).
- Data: raw ratings per rater from experiments/09_.../ratings/ (public, roster IDs in outputs only; no names in .tex).
- Pass/fail: PASS if both raters give gain with the same sign and H2 holds. FAIL if one rater reverses (rater effect). Heavily powered by only 2 raters, so report as diagnostic, not "rater-disjoint confirmation".
- Cost: $0, CPU. No new raters (but note the H-axis needs new raters for a real test = N5).

N3. Same-harness rerun of the old-set judges (removes the mixed-harness confound)
- Question: is the +0.51/+0.56 old-set overscoring (E25 line 32) judge-intrinsic or an artifact of API/Vals vs Codex/Claude Code harness?
- Hypotheses: H1 Astra and Opus on the 75 old artifacts, run through Codex CLI (read-only, no tools) and Claude Code (one-turn, effort high), keep mean overscore with interval above 0; H2 set-aware paired RPS difference stays within +-0.02 of E25.
- Primary: RPS, CE, TVD vs set-aware constant per set and pooled; secondary: bias, Spearman, Pearson.
- Data: frozen H2 request file sha256 6f5999833a09cd434005ff5d0d672a3c602fdf4c29b1df58173840883cd5ad7e (E25 RESULTS.md line 13), same four leave-task-out demos, 75 x 3 calls x 2 judges = 450 calls.
- Pass/fail: PASS (bias intrinsic) if both intervals stay >0; if bias collapses, report harness as the cause and scope the paper limitation.
- Cost: $0 extra on plans (E25 list-price equivalent ~$10-15 for 600 calls); hardware: Codex plan on skampere1 (personal Codex plan hit limit and reset 11-29; Stanford Codex sandbox and Vals Codex sign-in failed on 11-24, E25 line 77, 80), Claude Code plan. Check capacity first; no paid API.

N4. Ceiling-robust evaluation on the hard-item stratum, chosen without ratings
- Question: does the judge beat the set-aware constant where the constant is not "all 5s"?
- Stratifier: Exp 30 rank score (judge disagreement + entropy away from 5), file E30/results/next_ratings_priority_all_new_items_11-27-2026.csv, which does not use human ratings (E30 line 33). Top 25 vs bottom 25 of the 100 new items; old set stratified by human-free judge-disagreement tertiles.
- Hypotheses: H1 judge has lower RPS/CE/TVD than set-aware constant inside the top-25 stratum (interval excludes 0 for at least RPS or CE); H2 inside the bottom-25 stratum the judge ties the constant (both near all-5).
- Primary: RPS, CE, TVD within strata; secondary: bias, Spearman.
- Pass/fail: PASS if H1 on RPS interval < 0 on the top-25 stratum; otherwise "no gain where it matters" and say so. Only 61 ratings sit in the top 25 (E30 line 5), so expect wide intervals: report as exploratory, not confirmatory.
- Cost: $0, CPU. No raters.

N5. NEEDS RATERS (flagged): priority rating batch plus the Wave-2 roster document
- Question: does a new batch of ratings on the Exp 30 top-25 priority items (plus new tasks) lower the RPS upper bound, with H-disjoint raters?
- Part A (no person): write the dated Wave-2 roster follow-on (new T/A/H IDs, disjointness from DEV_HISTORY_445) and the pinned production-candidate SHA-256, as E34 results.md lines 16-17, 126 require. This is a document and can be done today.
- Part B (needs raters, Brando decisions from E15 README lines 40-46 first): send the top-25 queue to raters not in the exposed roster; wait for ratings.
- Hypotheses: H1 with >= 23 additional tasks the paired RPS upper bound < 0 (E30 extrapolation, a planning figure only); H2 point estimate stays near -0.035.
- Primary: RPS, CE, TVD; sealed single-shot; verdict by E33 rule (Falsified / Trustworthy / Promising_or_Incomplete).
- Cost: raters (people-time, E15 median 4.0 min per file; README line 40), $0 model cost if free lanes; do NOT start Part B without Brando's answers and the roster note.

## 6. Compute, lanes and "never do" rules

Lanes seen in repo text (unverified from this sandbox):
- skampere1: Codex CLI on the personal Codex plan (about 10M input tokens used for E25; plan reached its limit, reset Nov 29) and Claude Code on the Stanford Claude plan (E25 PREREG.md line 21; results/QA.md line 3; RESULTS.md lines 73-77). skampere2/3 are not named in the files I read.
- mercury2: free GPUs (RTX A4000, ids 0..5 or 0..7) used for Qwen LoRA (E28 RESULTS_11-26 line 127; PREREG lines 38, 68).
- Vals gateway: paid per call for Opus API; E21 spent $20.51 of a $300 cap (E21 results.md line 119; no Opus API route worked). Personal Claude login had expired in E25 (RESULTS.md line 73); Vals Codex sign-in blocked (line 80).
- Other lanes in use: Grok CLI (personal Grok lane), Antigravity CLI (Gemini 4 Argon), Cursor Grok 4.7 for CPU runs (E27 line 11; E29 line 7). Python NumPy 2.5.5 / SciPy 1.18.1 for E29-E34 (E34 results.md line 7).
- E31 found no Lean binary and no frontier API credential in its environment (results.md line 9). Lean 4.22.0 + Mathlib certificates live in VeriBench Exp 175 (E33 PLAN line 39). Local Lean on a Mac per Exp 23 README.
- Cost convention: plans = $0 extra; report list-price equivalent only (E25 line 5).

Never do (from repo text):
- No paid API without Brando's yes (AGENTS.md line 17; E33 PLAN line 16).
- No older Claude generations or small open-weight models for judge or rater-simulation runs unless Brando authorizes (AGENTS.md line 17; E33 PLAN line 16).
- No branches or PRs; no force-push; no .gitignore edits (AGENTS.md lines 19-25).
- Do not read or touch sealed test data or sealed Wave-2; do not fit/select a judge on DEV_HISTORY_445 and call it confirmation (E34 results.md line 15).
- Do not re-tune after seeing results (paper 07 line 27); no new verdicts outside the PREREG rule.
- No credentials, rater names, or rater-level rows in Git outputs or .tex (AGENTS.md lines 23, 81; E34 results.md line 122). Never infer or fill rater metadata; keep raw sheet values (AGENTS.md line 70).
- Do not rewrite a delivered packet in place; keep Sheets/CSV schema identical (AGENTS.md lines 82, 99).
- Do not claim certification or "trustworthy" from beating the constant (E32 results.md line 20; paper 02_introduction.tex lines 15-17).
- Do not overclaim "works": E27 is promising (CI misses by 0.002-0.003); E33 timeouts remain unresolved, never negative labels (PLAN line 29).
- Defense is 12-10-2026; E33 Wave-2 collection cannot start before 12-11-2026 (PLAN line 118).
