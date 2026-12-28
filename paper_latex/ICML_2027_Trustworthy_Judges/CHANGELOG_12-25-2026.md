# ICML 2027 compact-main restructuring (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/CHANGELOG_12-25-2026.md>

**TLDR:** The initial compact draft replaced the earlier 33-page manuscript. The 12-25-2026 versions incorporated Experiments 87 and 88. The current versions also include Experiment 89 and the derived boundary counterexample.

**Date:** 12-25-2026  
**Last updated:** 12-26-2026 12:25 CST

## Layout and builds

- Replaced the long main files `01_abstract.tex` through `08_statements.tex` with a compact argument and moved the full prior narrative into `11_supplementary_experiments.tex`, `12_supplementary_appendix.tex`, and `13_supplementary_limitations.tex`.
- Kept derivations, the rating rubric, harnesses, and traceability in the two-page `10_appendix.tex` core appendix.
- Added the `supplementary` switch in `00_main.tex` and the `00_main_supplementary.tex` wrapper. Supplementary-only labels use the `supp:` prefix; the main build has no supplementary-only references.
- Updated `build.sh` to remove stale PDFs and fail closed on TeX errors, BibTeX warnings, undefined references, duplicate destinations, and overfull boxes.
- Verified 33 main labels and 60 supplementary-only labels with no duplicates. Both integrated builds compile without overfull boxes, undefined references, or duplicate destinations.
- Rebuilt the separate 37-result, 69-page mega report. Recent fragments 23 and 68–80 have no overfull warnings of 20 pt or more; the remaining severe warnings are confined to older Experiments 40–45.

## Page map following the transfer and Lean audits

| PDF | Total pages | Main narrative and statements | References | Core appendix | Supplementary evidence |
|---|---:|---|---|---|---|
| `00_main.pdf` | 13 | pp. 1-8 | pp. 9-10 | pp. 11-13 | not included |
| `00_main_supplementary.pdf` | 49 | pp. 1-8 | pp. 9-10 | pp. 11-13 | pp. 14-49 |

The pre-restructure source backup is private scratch evidence, not a submission artifact. The earlier `CHANGELOG_12-07-2026.md` is unchanged.

## Claim and provenance corrections

- Made ranked probability score primary, with cross-entropy and total variation distance secondary and correlations secondary diagnostics.
- Separated old, new, pooled, development, corrected-label, and later unreviewed rating freezes; later ratings are not retroactively inserted into frozen analyses.
- Corrected Experiment 22's denominator to 10 test tasks, 30 artifacts, and 78 ratings; assigned the opened 449-rating panel to Experiment 50.
- Named Experiment 35 as the source of the set-only Spearman ratio $0.6656/0.7746=85.93\%$, distinct from Experiment 40's different 85.9% within-task gain share.
- Preserved negative verdicts, cue leaks, incomplete banks, ensemble failure, the unresolved shared Lean timeout, and opened-panel limitations.
- Marked Experiment 73 Part B as withdrawn, Experiment 74 as the initial replay superseded by Experiment 76, and Experiment 76 as the final clean-scope sequential certification record.
- Defined miscalibration (MCB) as the Murphy score gap from isotonic fitting, reported before/after values beside numerical claims, and named temperature or ordinal fitting as the actual operation. Literal paths and code identifiers remain unchanged.
- Used the upper bounds $p\le0.0167$ and $p\le0.0473$ where the exact values are $0.0166015625$ and $0.0472412$.
- Integrated Experiments 78–80 only from their landed records (`809dbcb4`, `2b628152`, and `a4e9f42f`) and the reviewed integration commit `07905fe3`, with dual-company QA receipts under `qa/`. Their opened-panel and bounded-witness limitations remain explicit.
- Corrected the Experiment 22 provenance path and checked every literal core-appendix path against the repository.

## Anonymity and disclosure

- Scanned TeX source, comments, BibTeX, and rendered PDF text for absolute paths, institution and rater identifiers, private names, and placeholders.
- Rebuilt the Carbon public QA receipt as a strict metadata-only allowlist after the raw delta scan found residual split path fragments. Original raw bytes remain in private scratch; public hashes, withheld fields, and validation counts are recorded in `paper_latex/mega_tech_report/qa/carbon_light_12-23-2026.redaction.json`.
- Removed an identifying supplementary source comment and replaced it with the experiment number and source SHA-256.
- Retained the public VeriBench citation in the third person under ICML's prior-public-work rule. Removed the unavailable anonymous concurrent-study citation and its framing.
- The anonymous author email and anonymous submission archive/link remain submission-time open items. The identified working README, changelogs, and public Git history must not be represented as an anonymous archive.

## Verification boundary

These edits used deterministic local checks and read-only claim review. They did not collect human ratings, open sealed data, contact co-authors, submit the paper, or authorize paid APIs. Two requested Vibe GLM dispatches (`zai-glm-5-3` and `zai-glm-5-3-flash`) were stopped because the runtime journal recorded `mistral-5-0-flash`; no GLM QA verdict is claimed. The frozen manifest, hash checker, and review prompt are preserved outside public Git and require refreshing after the integration commit.


## 12-26-2026 revision

The working title is *A Top-Rated Formal Specification Can Miss a Required Guarantee* (9 words). It states a concrete failure on a selected file and makes no claim about how often it occurs. Two alternatives are *Checking Input Boundaries Reveals a Missing Formal Guarantee* (8 words), which emphasizes the mechanism but omits human judgment, and *When Formal Specifications Earn Full Credit Despite Missing Guarantees* (9 words), which risks suggesting a broader case series. The title, abstract and appendix now distinguish the altered function from the actual model proposal.

The independent reviewer checked the earlier numerical and proof receipts. Follow-ups add a checked implication failure at a shared input, broader grouping, all component exclusions and an explicit description of what the limited reproduction package contains. Human collection disclosures, data-use decisions, a fresh disjoint panel and the completeness of the anonymous release remain open. Historical page counts below dated headings refer to earlier snapshots.

## 12-28-2026 revision

Added preregistered Experiment 90 (`S20`, preregistration commit `c444f4de`): exhaustive full-file dual-family screen (`claude-opus-5-5` + `gpt-6-astra`, `116/116` valid, zero truncation) plus deterministic Lean 4.22.0 verification across all `58/58` unanimous-`5/5` wild specifications (`19` tasks, `150` ratings), confirming `2/58 = 3.45%` (`CP95 [0.42%, 11.91%]`) strict statement defects across `2/19` tasks (`item094` Fibonacci domain narrowing + `item034` Base32 unconditionally false concatenation example rated `[5,5,5]`), `2/4` Astra false positives on outside-`Pre` `max_element [] = 0` defaults where `source.py` raises `IndexError` ($\kappa = 0.383$), and saved `H4` three-judge average `P(5) = 0.566` / `0.815` on the two broken files. Neutralized third-person VeriBench phrasing in `05_data.tex`, regenerated unused `fig_exp83_clustered_selective_risk_control.pdf` with Amendment 03 ceiling numbers and `Prop. 1`, rebuilt `00_main.pdf` (8.0-page main body, `165`-word abstract), `00_main_supplementary.pdf`, and `mega_tech_report.pdf`, and added `HONEST_ICML2027_READINESS_AND_AWARD_ASSESSMENT_12-28-2026.md`.
