# Experiment 42: Leave-one-judge-out and leave-one-feature-out ablation of `candidate-fsc-v1` on 175 outputs (12-02-2026)

**Doc link:** `experiments/42_leave_one_judge_and_feature_out_ablation_of_candidate_fsc_v1_start_02Dec2026/README.md`

**TLDR:** **Diagnostic, not confirmation** (`$0.00`, `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `no DT`, not Lean-checked proofs). Refits `candidate-fsc-v1` under its recorded 5-fold specifications across all `9` single-input leave-one-out (`LOO`) ablations, all `3` leave-one-judge-family-out ablations (`Astra`, `Opus`, `Argon`), and both modality-group ablations (`judges_only_5` vs `structural_only_4`). **No single input or single model family carries the result (`PASS — NO SINGLE INPUT CARRIES THE RESULT (diagnostic)`):** `9/9` single-input LOOs and `3/3` family LOOs still beat `foldwise_set_aware_constant` (`RPS 0.0678..0.0729` vs `0.1186`), `0/9` single-input removals exclude `0` on pooled `dRPS` vs full (`drop_thm_ratio` `+0.0045 [-0.0003, +0.0096]`, `drop_astra` `+0.0030 [-0.0001, +0.0067]`), whereas dropping all `5` LLM judges (`structural_only_4`) degrades `RPS` by **`+0.0351 [+0.0114, +0.0600]`** (`0.0684 -> 0.1035`) and fails to beat the constant.

## Files

- [PREREG.md](PREREG.md): Pre-registration and pre-ablation `SciPy` alignment Amendment 1.
- [results.md](results.md): Full ablation report (`RPS`, `CE`, `TVD` primary; correlations secondary; source-file appendix).
- [scripts/run_exp42_ablation.py](scripts/run_exp42_ablation.py) & [tests/test_exp42_ablation.py](tests/test_exp42_ablation.py): Reproducible CPU script and unit tests.
- [results/](results/): `exp42_ablation_12-02-2026.json`, `exp42_ablation_summary_12-02-2026.csv`, and `fig_exp42_ablation.png` (`ax.grid(True)`).
- LaTeX report fragment: [../../latex/results/42_leave_one_judge_and_feature_out_ablation.tex](../../latex/results/42_leave_one_judge_and_feature_out_ablation.tex).

## Reproduce (`$0.00`, CPU only)

```bash
unset OPENAI_API_KEY ANTHROPIC_API_KEY GEMINI_API_KEY XAI_API_KEY
python3 -m unittest discover -v -s experiments/42_leave_one_judge_and_feature_out_ablation_of_candidate_fsc_v1_start_02Dec2026/tests
python3 experiments/42_leave_one_judge_and_feature_out_ablation_of_candidate_fsc_v1_start_02Dec2026/scripts/run_exp42_ablation.py
```
