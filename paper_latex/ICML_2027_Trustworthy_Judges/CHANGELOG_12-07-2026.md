# Changelog 12-07-2026: scope the ICML 2027 paper to the evidence of Experiments 38 to 52

Every number below was checked against the named `experiments/<n>_*/results.md`. Nothing was run; no results file was touched. Build: `./build.sh`, no undefined references or citations, 23 pages.

## Claims changed (old -> new)
| Where | Old | New | Source |
| --- | --- | --- | --- |
| Abstract, intro | Claims ended at the 20-task judge and the 445-rating candidate | Scoped to what survived 38-52: candidate-fsc-v1 beats the set-aware constant (RPS 0.0684 vs 0.1186, paired -0.0502 [-0.0726,-0.0290], CE 1.003 vs 1.308, TVD 0.345 vs 0.492) on the opened 445-rating panel, labelled diagnostic, stacker fitted on that panel | Exps 40, 42 |
| Abstract, 5.6 | (absent) | Shuffle controls pass; no single input or family carries it; structural counts alone do not beat the constant (-0.0152 [-0.0378,+0.0058]); binary set identity alone reproduces 85.9% of pooled Spearman | Exps 40, 42, 35 |
| Abstract, 5.6 | (absent) | Cheap proxy FAILED: paired RPS -0.0109 [-0.0424,+0.0226] on 20 test tasks, underpowered (frontier F8 -0.0351 [-0.0764,+0.0020]) | Exp 43 |
| Abstract, 5.6 | (absent) | Diagnostic on opened data: 28.7% narrower from 10 to 25 tasks; 0.13% from at most two to all available ratings (200 to 250 total; reworded in the mega-QA section below); the Exp 41 FAIL is a threshold miss (0.7131 vs 0.70) | Exp 41 |
| Abstract, 5.6 | "pre-registered or dated" experiments | Provenance stated honestly (corrected in the mega-QA section below): git shows pre-registration before scoring for Exps 38, 49, 50, 51; 40-45 share one commit with their results; 46 and 47 PREREG commits come after their first calls; Exp 52 shares a commit with its results; 38-45 had one light review (appendix I) | digest of git history |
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
- Exp 52's folder number collides with the earlier reservation of "Experiment 52" for the natural-spec study (NOT_BUILT) in Exp 51's PREREG (line 23) and NATURAL_SPEC_FEASIBILITY.md; the repo's Exp 52 is the correlation study (now a footnote in the paper). Earlier text here said Exp 51's number collided; that was wrong.
- PAGE BUDGET STILL FLAGGED: main text (through the Conclusion, page 14; references start on page 15) runs to about 14 pages against the ICML limit of 8 (README_11-24-2026.md assumed 7): Brando to decide what moves to the appendix. The mega-QA fixes did not try to cut; the PDF is 23 pages.
- AAAI and TMLR folders untouched. Neither carries the Exp 25-52 evidence (AAAI legacy evidence and the TMLR audit of an earlier GPT-5.3-Codex judge predate it); the TMLR bias of -0.825 is for that judge and is not in conflict with the +0.4 to +0.6 overscoring of the later H2 judges.
- Not verifiable here: bootstrap intervals (copied from the results files, not re-bootstrapped), the Lean build of Exp 52, the Exp 52 raw data (fetched, not committed), and git order of Exps 38-47.

## Mega-QA fixes (12-07-2026, second pass)
Sources: reviews by Claude Code (Opus 5.5) and Grok Build (Grok 4.7) of commit ca5f88ba, each item re-checked against the repo files before it was applied. No result was re-run and no number was added that is absent from a results file.

| Item | Where | Change | Verified against |
| --- | --- | --- | --- |
| Exp 51 M2 "only inconclusive because families were not built" | 06 (Exp 51 section) | Now names three blockers: over-strong and missing-domain families not built; buggy_helper has 2 clusters (detection 2/2 [0.342,1.000]); dropped-property detection 18/20 [0.686,1.000] is below 0.70 at the lower bound. QUALIFIES also needs every family on at least 10 clusters | 51 PREREG.md line 39, results.md family tables |
| Exp 51 power sentence | 06 | 1.5%-7.3% qualify only at true detection 0.85 and false alarm 0.05; about 72.0%-73.3% (720 to 733 of 1000) at 0.95 and 0.01 | 51 results/power.json |
| Exp 51 pooled false alarms | 06 | Added 1 of 126 pooled control false alarms beside 0 of 100 rewrites. The one alarm is on an identity control (1/25), not the single equivalent control (0/1) | 51 results.md control table |
| Exp 41 "two to four ratings per artifact" | abstract, intro, 06, README row 41, conclusion | Reworded to at most two versus all available ratings (200 vs 250 total, mean 2.5 per artifact); 0.13% is the effect of 50 extra ratings; "bottleneck" softened to a diagnostic on opened data (H1 FALSE under its PREREG) | 41 results.md grid, PREREG H1 |
| Exp 50 freeze | abstract | Exp 50 scored against the 449 ratings of the 11-30-2026 freeze, not the 445; H4 prompt stated as not blind | 50 results.md |
| Exp 51 coverage | abstract | Astra completes 314/314 items with gold and 313/314 without | 51 results.md |
| Exp 46 harness | 06, appendix harness table | Astra, Sol, Opus and the open-weight models ran on a university AI API gateway (openai SDK 2.24.0); only Argon used the Gemini API. Wording kept anonymous for double-blind review (no institution name) | 46 results.md line 21, scripts/common46.py |
| Exp 46 "validates" | 06, 07 | "scores how well judges forecast admission (its falsifier fired)" and "score admission" | 46 results.md bottom line (H2 FALSE for every complete arm) |
| "Negative results stay negative" | 07 | Limited to the rules as written; points to the disclosed changes (Exp 46 prompt, generator, keyword baseline; agy_argon kept under an amendment; Exp 41 FAIL read as a threshold miss) | 46 amendments, 28 PREREG amendment |
| Provenance claim "only 49, 50, 51" | 07, intro, appendix table I | Git shows: Exp 38 PREREG b8211757 (12-02 20:58) before its calls (21:10-21:23); Exps 40-45 share 00a001f3 with results; Exp 46 PREREG 3de99dfd (21:11) after the 21:05 smoke test and 21:10 Set A launch; Exp 47 PREREG b5630b0d (21:21) after those calls; Exp 49 6e1d18a0, 50 6ff45780, 51 b0954381 precede results; Exp 52 shares 26ed52a1 | git log, 46 RELAUNCH_LOG.md, 38 results.md |
| First conclusion sentence vs Exp 50 | 07, abstract | Names the prompt: H2 judges of Exp 25 do not beat the set-aware constant; zero-fit H4 judges of Exp 50 (Argon, Opus, ensemble) do, Astra does not | Exps 25, 50 |
| Abstract order | abstract | Leads with RPS 0.195 vs 0.184 (paired +0.012 [-0.090,+0.109]) and says Spearman 0.83 after; intervals stated as task-clustered bootstrap | 22 results.md |
| "Much of the gain is task-level" | 06 | Cohort-dependent: old 82.2% survives within-task shuffle, new 14.1% survives (85.9% within-task); pooled null mean -0.0302 vs observed -0.0502, about 60% survives | 40 results/exp40_falsifier JSON |
| README row 50, 45, 52/13 | experiments/README.md | Argon, Opus, ensemble +0.0128..+0.0150 and Astra +0.0458; "unfitted"/"fitted"; BiGGen biases -0.21 to +0.14 (Prometheus-8x7B +0.14 [+0.08,+0.20]), not "nearly level". Same wording fixed in the Exp 52 README, results.md TLDR and SLIDE.md | 50 results/analysis50_stageA.json, 52 results.md headline table |
| AI disclosure TODO | 08 | Red TODO removed; short factual statement that AI assistants executed the experiments and wrote the code and text under the authors' direction | repo practice |
| Exp 50 missing figure | 50 results.md | fig50_stageA.png link replaced by a note (file never committed) | experiments/50 results folder |
| Exp 52 number collision | 06 footnote, this changelog | Footnote added in the Exp 52 section; changelog sentence corrected | 51 PREREG.md line 23 |
| Exp 51 amendments order (Codex) | appendix table I | Pre-registration and bank freeze precede the first call; Amendments 2 and 3 (commits 000bffc3 10:46, 3ec306f9 10:58) followed the Astra smoke test and preceded the runs they affect | 51 AMENDMENT_02/03 headers, git log |
| Exp 49 clean-target numbers (Codex) | 06 | 0.0550 vs 0.0550 is the human-rating RPS of the Lean-clean conditional forecast; binary-target Brier is 0.000149 vs the same constant value | 49 results.md, results/summary.json |
| Exp 51 table denominators (Codex) | 06 table caption | Detection rows labelled observed-only (M1 181/187; 181/188 counting the one uncalled defect as missed); Brier and CE are missing-inclusive | 51 results/analysis.json |
| Non-significance wording (Codex) | 06, 07 | Exp 50: "no statistically resolved difference; non-inferiority not established", literal protocol label kept; Exp 32 bias +0.186 [-0.096,+0.442]: "stable positive bias not established" | 50 analysis50_stageA.json, 32 results.md |
| Exp 42 amendment (Codex) | 07 limitation bullet | Added that Exp 42 amended its numerical reproduction tolerances after inspecting the full refit and before any ablation | 42 PREREG.md Amendment 1 |
| Judge output format and floor (Codex) | 04 | H4 returns an explicit probability vector; Exp 50 floor is 1e-3 for every forecaster | 50 PREREG.md section 3 |
| Exp 50 Opus TVD rounding (Codex) | 06 table, 50 results.md | -0.105 [-0.161, -0.050] (was -0.106 [-0.162, -0.050]) | analysis50_stageA.json (-0.10546, [-0.16148, -0.04994]) |
| Exp 42 candidate row (Codex) | appendix table | Spearman 0.775, Pearson 0.898 (published); caption says ablation rows are SciPy 1.17.1 refits | 42 results.md |
| Exp 41 appendix table (Codex) | appendix | "4 ratings" relabelled "all available ratings"; the cap is not uniform depth (two files have four ratings) | 41 results.md |

Codex review (GPT-6, Codex harness) arrived while this pass ran and was applied after verification; every item above marked Codex was re-checked against the named file. Not adopted from Codex as stated: its README range "+0.0128 to +0.0458 across all four arms" is correct and the README now gives both pieces (three arms up to +0.0150, Astra +0.0458).

Declined or adjusted: the instruction to write "Stanford AI API gateway" was applied as "a university AI API gateway" because the paper is anonymized for double-blind review and earlier passes removed institution names. Page budget not cut (see above).

## Second QA pass (12-07-2026, fourth review: Antigravity CLI, Gemini 4 Carbon high)

Source: `/var/lib/agent/scratch/AT-3860/qa/agy_ttj.txt`, checked item by item against the repository results files. Most items had been applied in c2818f26; only what remained was changed.

| Item | Status | Change and source |
|---|---|---|
| Table `tab:exp50` column order | Applied | `RPS vs held-out human [95%]` now precedes Spearman and Pearson (caption says "seventh column"); values unchanged. 50 results.md lines 39-59, analysis50_stageA.json |
| `experiments/README.md` "calibration / uncalibrated / calibrated ensemble" | Partly done in c2818f26, remainder applied | Line 41 already read "unfitted" and "fitted ensemble"; line 24 still said "logit-pool calibration" and now reads "logit-pool fitted head". No "calibrat*" remains in the README. |
| README row 46 model and harness names | Applied | `gpt-6-astra`, `gpt-6.1-sol`, `claude-opus-5-5` via the Stanford AI API gateway (openai SDK 2.24.0); `gemini-4-argon` via the Google Gemini API; `scripts/judge.py`. 46 results.md line 21 |
| README row 49 names | Applied | No model call; Lean 4.22.0 with Mathlib 79e94a09; cached `gpt-6-astra` (Codex CLI), `claude-opus-5-5` (Claude Code, Antigravity), `gemini-4-argon` (Antigravity). 49 results.md lines 5 and 79-87 |
| README row 50 harnesses and dTVD | Applied | Harnesses added; paired TVD `-0.105` to `-0.152` for Argon, Opus and the ensemble. The review wrote `-0.106`; the receipt is `-0.10546` (analysis50_stageA.json), which rounds to `-0.105`, so `-0.105` is used. The `+0.0458` Astra bound was already in the row. |
| README row 52 note | Applied | Exp 51 PREREG.md line 23 reserved "Experiment 52" for the natural-spec study (NOT_BUILT); folder 52 is a different study. |
| `tab:exp51` M1 denominators | Already done | Rows labelled observed-only (181/187, n=313); 181/188 missing-inclusive in the caption. |
| `tab:app40` 0.775 / 0.898 | Already done | Candidate row prints the published 0.775 / 0.898; caption says ablation rows are SciPy 1.17.1 refits. |
| Appendix harness and model names for Exp 49 | Applied | `10_appendix.tex` Table 10 row for Exps 44, 46, 47, 49 now names the cached Astra, Opus and Argon harnesses and Lean 4.22.0. |
| Abstract wording | Applied | "task-cluster bootstrap 95% interval"; RPS 0.195 vs 0.184 already precedes Spearman 0.83 in abstract, introduction and Section 5.1. |
| Provider-API, bulk-snapshot, "validates" statements | Already done | Text already names gateway versus Gemini API, states the git order per experiment, and uses "score"/"not tested" for Lean admission. |
| 8-page ICML limit | Flagged, not cut | The main text runs to page 15 (statements spill onto p. 15), references on pp. 15 to 16, appendix from p. 17, 23 pages total. README_11-24-2026.md updated; Brando decides what moves to the appendix. No red TODO remains in the PDF. |

Build: `build.sh`, 23 pages, no undefined references or `??` in the PDF text.
Declined: "Stanford AI API gateway" is kept as "a university AI API gateway" in the anonymized paper (double-blind); the repository index README names it.
