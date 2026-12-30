# What exactly did the proof rule out? · 12-30-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/93_check_gold_contract_on_the_single_rank_reversing_file_start_30Dec2026_end_30Dec2026/RESULTS_contract_coverage.md>

**TLDR:** On item098, the candidate’s first clause uniquely determines the output for every Lean string. All five reference clauses follow for every implementation satisfying that clause.

The [sensitivity analysis](../92_bound_judge_rank_reversals_under_missed_defects_on_100_files_start_30Dec2026_end_30Dec2026/RESULTS_missed_defects.md) identified a single file that could reverse the ranking by itself. We selected that file after seeing the 89 scenarios and [froze the implication](PREREG.md) before checking it. The answer addresses a particular missing guarantee. It leaves other defects and the possibility of a tie open.

## Proof map

| Question | Declaration in [Contract.lean](Contract.lean) | Checked answer |
|---|---|---|
| Does the candidate cover every required input? | domain | Both preconditions admit every string. |
| Are we checking the original clauses? | candidateLink and goldLink | At the actual functions the extracted formulas are definitionally equal to the supplied clauses. |
| Could the premise be impossible? | actual and realized | The candidate’s correctness theorem supplies a satisfying implementation. |
| Is equality specific to the two programs? | flatFold and determines | For any satisfying function, list induction and string extensionality force the same result. |
| Which obligations follow? | covers | The empty string, doubled length, each singleton, character preservation and even length all follow. |
| Are the imperative programs connected? | imperative | The original equivalence results transport the equality. |
| Would a wrong program pass? | negative | The identity function fails both contracts on the input “a”. |

## What a reader can verify

The [assembler](check_contract.py) checks frozen hashes before constructing a temporary Lean module. The [receipt](certificate.json) records 10 transfer and control declarations, 31 named candidate theorems and 24 candidate examples, with only standard axioms. Three reference linter warnings remain. The [isolated package](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/appendix_h.zip) contains the assembled proof and the numerical analysis that selected this file.

This result has no sampling interval. A contract can be complete relative to a given reference while the reference misses a user's requirement. No file was relabeled.

[Run record](results.md) · [Dated Google Doc](https://docs.google.com/document/d/1TgQybJdr1_5gZq0szhU2mi1xyD_rhWrx2plfNyoT2jc/edit?tab=t.vky9e2cigzmv) · [Paper](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/00_main.pdf) · [Supplement](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/00_main_supplementary.pdf)
