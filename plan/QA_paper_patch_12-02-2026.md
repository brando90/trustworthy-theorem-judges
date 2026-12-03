# Mega QA of `plan/patch_paper_updates.diff` before applying it to the ICML 2027 draft (12-02-2026, about 21:55 PST)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/plan/QA_paper_patch_12-02-2026.md>

**TLDR:** The Stage 1 paper patch (stale 247-rating numbers -> dated 247 / 250 / 251 / 254 freezes, Exps 28-37) was audited number by number by three independent reviewers before it was applied. All three: APPLY-WITH-FIXES. Every confirmed finding below was fixed in the same commit; the PDF builds (15 pages, no LaTeX errors, no undefined references). Applied by Trustworthy AI Judges For VB (AGI) Grok Bot.

Reviewers (one call each, same prompt: the diff plus the cited result files of Exps 27, 28, 30, 34, 35, 36, 37; API harness, `scripts` on skampere1): `gpt-6.1-sol` and `claude-opus-5-5` (Stanford AI API gateway), `gemini-4-argon` (Gemini API).

| # | Finding (reviewers) | Check against files | Action |
| --- | --- | --- | --- |
| 1 | "89.3% of its Spearman" attributes F8's 20-task share to `candidate-fsc-v1` (GPT, Claude) | Exp 35 results: 0.7821/0.8762 is F8 | Fixed in abstract and introduction |
| 2 | "+2,240 ratings leave the upper bound at +0.002" too precise (GPT) | Exp 30: median upper bounds +0.0018 to +0.0028 | Reworded; 51 families stated as an estimate under the simulation assumptions (GPT, Claude) |
| 3 | `-0.036` head is G9, a post-hoc H4 + Qwen3-8B hybrid, not a pure three-family head (GPT, Claude) | Exp 28: `G9_h4_3fam_q8b_global`; FG7 all-frontier `-0.0336 [-0.0737, +0.0055]` | Renamed in abstract, intro, Sec. 6; FG7 added; post-hoc label added |
| 4 | T08 "+0.0014" is the CI upper bound, not the estimate (Claude) | Exp 36: `-0.0179 [-0.0407, +0.0014]`, FAIL (diagnostic) | Fixed in intro; FAIL stated in Sec. 6 |
| 5 | "35-ID roster" matches no count (GPT, Claude) | Exp 34 lists 34 or 37 IDs depending on May IDs | Replaced by "the exposed roster listed in Experiment 34" |
| 6 | "251 committed rows on 11-29-2026" unsupported (all three) | Exp 09 commit `10b4535` (11-29-2026): "251 main numeric ratings across 7 active raters" | Kept (verified) |
| 7 | Residual interval `[-0.096, +0.442]` and "center-compression" unsupported (GPT, Claude) | Exp 32 results: interval verified; compression shown on the new cohort, old cohort "not a stable shift" | Interval kept; wording narrowed to "not a stable shift" |
| 8 | Earlier-panel counts 25 / 17 / 7 / 1 unsupported (all three) | cert-judge Exp 41 REPORT: 1 missing, 7 matched, 17 unmatched | Kept (verified) |
| 9 | 5 raters, 73% fives, 55 of 100 with two ratings at 11-24 unsupported (GPT) | Exp 26 RESULTS 11-24: 55 files with 2 raters; 180/247 fives = 72.9%; raters T05, T06, T08, T12, V04 | Kept (verified) |
| 10 | Exp 37 hard-stratum gain shown without its oracle-constant caveat (Claude) | Exp 37: `-0.0413 [-0.0849, +0.0066]` vs oracle within-stratum constant, 11 tasks | Added in intro; "tenfold" -> "about 10.6x", exploratory 11-task note |
| 11 | Patch deleted the Opus lower-effort and harness-mixing caveats (Claude) | Exp 35 confirms effort difference | Restored in Limitations |
| 12 | `agy_argon` failed its pre-registered >= 0.99 label-in-prompt bar and was kept (Claude) | Exp 28 | Stated in Limitations |
| 13 | Intro heading "A judge that works" contradicts "promising, not works" (Claude) | - | Renamed "A judge built for the question" |
| 14 | "Judge forecasts are sampled histograms" now false for H4 (Claude) | - | Qualified |
| 15 | Table row label "Pooled (DEV_HISTORY_445) 442/445/449" (Claude) | - | Relabelled by freeze date |

Not changed: G9 is a 250-rating snapshot result (now said explicitly); appendix harness row for Qwen3-8B (left for the next pass, noted here).
