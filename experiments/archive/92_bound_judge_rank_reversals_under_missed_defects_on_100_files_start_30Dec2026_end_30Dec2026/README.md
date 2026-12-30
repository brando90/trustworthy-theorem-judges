# Can missed defects reverse the judge ranking on 100 Lean files? (12-30-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/92_bound_judge_rank_reversals_under_missed_defects_on_100_files_start_30Dec2026_end_30Dec2026/README.md>

**TLDR:** See the [one-miss sensitivity analysis](RESULTS_missed_defects.md) · [Google Doc](https://docs.google.com/document/d/1TgQybJdr1_5gZq0szhU2mi1xyD_rhWrx2plfNyoT2jc/edit?tab=t.vky9e2cigzmv)

**As of 12-30-2026.** This experiment tests whether prioritizing model-written specifications by predicted human coverage still finds defects relative to VeriBench when both screeners can miss them.

See the [frozen analysis plan](PREREG.md), [results](results.md) and [checkpoint](CKPT_wave3.md). This analysis reuses the open panel. Human collection remains gated in Experiment 39.

## Reproduction

From this directory use Python 3.11, pytest, PyMuPDF and Matplotlib. The numerical code itself uses the standard library. For the optional original-file replay, PACKET points to a built copy of Experiment 09's main_rating_task with its pinned Mathlib and Lean 4.22.0. Source files are read from the current checkout. Use a new output path to preserve the recorded deadlines.

~~~sh
python3 -m pytest -q test_exp92.py
python3 verify_numbers.py
python3 make_appendix.py --out /tmp/appendix_h.zip
lean -j1 RankBudget.lean
python3 replay.py "$PACKET" --workers 1 --out /tmp/replay.json
~~~

The [isolated package](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/appendix_h.zip) starts from doubled ranks, rating bands and screen decisions, with no individual rating rows. It includes the selected pair of Lean files in a single checked assembly. Reproducing the exact arithmetic from these reduced inputs gives the same numerical receipt byte for byte. It covers the new ranking analysis and both proofs. The earlier screens, bootstrap and diagnostic replay require the full checkout.

To regenerate the tracked receipt and vector plot in a disposable checkout, run the following.

~~~sh
python3 analysis92.py
python3 plot_bounds.py
~~~
