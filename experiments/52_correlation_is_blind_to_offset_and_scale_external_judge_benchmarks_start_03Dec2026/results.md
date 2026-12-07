# Exp 52 results — correlation is blind to offset and scale: proof + external judge benchmarks

**TLDR:** **H0 holds** (Lean 4 + Mathlib proof builds with no `sorry`; numerically |Δr| ≤ 3.3e-16 under every affine map on real data). **H1 SUPPORTED** (2 of 3 external benchmarks): on SummEval (G-Eval GPT-4) and HANNA (ChatGPT), LLM judges correlate r ≈ 0.5–0.6 with humans yet under-grade by 0.7–1.7 points on a 1–5 scale (cluster-bootstrap CIs exclude 0), so Lin's CCC / ICC(A,1) fall to 0.19–0.42. On BiGGen-Bench, judges at similar r (0.56–0.66) have small biases (−0.21 to +0.14, all below the 0.3 bar; GPT-4-Turbo −0.05 [−0.10, +0.01], Prometheus-8x7B +0.14 [+0.08, +0.20]; CCC ≈ r). Same r, very different absolute agreement — r alone cannot tell the two cases apart. $0 API, CPU only.

Preregistration: [PREREG.md](PREREG.md) (written before any metric was computed). Derivation: [DERIVATION.md](DERIVATION.md). Proof: [lean/CorrInvariance.lean](lean/CorrInvariance.lean).

## Figure

![](results/fig_corr_blind_to_offset.png)

[results/fig_corr_blind_to_offset.pdf](results/fig_corr_blind_to_offset.pdf) — top: human vs judge with the identity line; bottom: Bland–Altman (bias and 95% limits of agreement).

## H0 — the math (deterministic)

- **Lean:** `lake build CorrInvariance` succeeds (Lean 4.22.0, Mathlib v4.22.0, the repo's pins). `#print axioms` on all headline theorems shows only `propext, Classical.choice, Quot.sound` — no `sorryAx` ([lean/check_axioms.lean](lean/check_axioms.lean), output in [results/lean_axioms.txt](results/lean_axioms.txt)). Proven: `pearson_affine_{left,right}_pos` (r(a+bx, y) = r(x, y), b > 0), `pearson_affine_{left,right}_neg` (sign flip, b < 0), `meanBias_shift`, `mse_shift_self` (judge = human + c has MSE c²), `ccc_shift_self_lt_one`, and `perfect_correlation_with_any_bias` (for any non-constant human scores and any c ≠ 0, the judge human + c has r = 1, bias c, MSE c², CCC < 1), with a concrete 2-item witness.
- **Simulation** ([results/simulation.json](results/simulation.json)): 2,000 random datasets; max |Δr| under a + b·judge (b > 0) = 7.8e-16; sign-flip error 5.6e-16; Spearman change under a strictly increasing nonlinear map = 0.
- **Real data** ([results/summary.json](results/summary.json)): on all 129 benchmark × dimension × judge rows, max |Δr| under three affine maps = 3.3e-16, Spearman change under exp(·) = 0.

## H1/H2 — external benchmarks (headline rows, prespecified)

Bias = judge − human on the 1–5 scale; 95% CI from a cluster bootstrap over source items (SummEval source document, HANNA writing prompt, BiGGen instance; 2,000 resamples, seed 0). Item-level bootstrap CIs (in `metrics.csv`) are narrower and lead to the same conclusions except where noted.

| Benchmark | Dimension | Judge (released scores) | n | Pearson | Spearman | Mean bias [95% CI] | ICC(A,1) | Lin CCC |
|---|---|---|---:|---:|---:|---|---:|---:|
| SummEval/G-Eval | coherence | GPT-4 (G-Eval, mean of 20) | 1600 | 0.58 | 0.57 | -0.73 [-0.80, -0.66] | 0.39 | 0.39 |
| SummEval/G-Eval | consistency | GPT-4 (G-Eval, mean of 20) | 1600 | 0.58 | 0.50 | -1.01 [-1.07, -0.94] | 0.37 | 0.37 |
| SummEval/G-Eval | relevance | GPT-4 (G-Eval, mean of 20) | 1600 | 0.61 | 0.59 | -0.72 [-0.79, -0.66] | 0.42 | 0.42 |
| BiGGen-Bench human_eval | overall (task rubric) | GPT-4 | 2780 | 0.60 | 0.57 | -0.14 [-0.19, -0.08] | 0.59 | 0.59 |
| BiGGen-Bench human_eval | overall (task rubric) | GPT-4-Turbo-04 | 2780 | 0.63 | 0.60 | -0.05 [-0.10, +0.01] | 0.62 | 0.62 |
| BiGGen-Bench human_eval | overall (task rubric) | Claude (as released) | 2780 | 0.56 | 0.53 | -0.05 [-0.11, +0.01] | 0.55 | 0.55 |
| BiGGen-Bench human_eval | overall (task rubric) | Prometheus-8x7B (mean of 5) | 2708 | 0.56 | 0.52 | +0.14 [+0.08, +0.20] | 0.49 | 0.49 |
| BiGGen-Bench human_eval | overall (task rubric) | Prometheus-8x7B-BGB (mean of 5) | 2708 | 0.66 | 0.62 | -0.21 [-0.27, -0.16] | 0.63 | 0.63 |
| HANNA | relevance | ChatGPT prompt 1 | 1056 | 0.43 | 0.37 | -0.80 [-0.89, -0.70] | 0.33 | 0.33 |
| HANNA | coherence | ChatGPT prompt 1 | 1056 | 0.56 | 0.45 | -1.68 [-1.73, -1.63] | 0.19 | 0.19 |
| HANNA | empathy | ChatGPT prompt 1 | 1056 | 0.43 | 0.38 | -0.82 [-0.88, -0.76] | 0.28 | 0.28 |
| HANNA | surprise | ChatGPT prompt 1 | 1056 | 0.30 | 0.24 | -0.64 [-0.71, -0.57] | 0.22 | 0.22 |
| HANNA | engagement | ChatGPT prompt 1 | 1056 | 0.50 | 0.41 | -1.30 [-1.35, -1.25] | 0.21 | 0.21 |
| HANNA | complexity | ChatGPT prompt 1 | 1056 | 0.51 | 0.47 | -0.94 [-1.00, -0.88] | 0.30 | 0.30 |

- **H1 verdict: SUPPORTED.** Qualifying pairs (r ≥ 0.5, |bias| ≥ 0.3 with CI excluding 0, CCC ≤ r − 0.1) exist in SummEval (coherence, consistency, relevance) and HANNA (coherence, engagement, complexity); none in BiGGen (its biases are < 0.3). 2 of 3 benchmarks ≥ the preregistered 2.
- **H2 (descriptive):** bias CI excludes 0 in 14/14 headline rows (item bootstrap) and 12/14 (cluster bootstrap; the two exceptions are BiGGen GPT-4-Turbo and Claude); 94.6% of all 129 rows including sensitivity rows. Median r − CCC on headline rows = 0.13 (0.19–0.37 on SummEval/HANNA; ≤ 0.07 on BiGGen).
- **Consistency vs agreement:** for HANNA coherence, ICC(C,1) (consistency, offset-blind) = 0.55 while ICC(A,1) = 0.19 (pingouin cross-check matches our ICC(A,1) to 1e-15). Reporting "ICC" without the form hides exactly this.
- **Real-world scale mismatch (sensitivity row):** G-Eval's fluency prompt uses a 1–3 scale while SummEval humans used 1–5. r = 0.60 is unaffected; bias = −2.03, CCC = 0.09.
- **Sensitivity rows** (HANNA prompts 2–4 and the four open-weight judges released by the HANNA authors): median bias per judge ranges −0.95 to +0.76 with r 0.18–0.49 ([results/metrics.csv](results/metrics.csv)). Direction of bias is judge-specific (Llama-13B over-grades, ChatGPT under-grades).

### Affine demo (same data, judge shifted / rescaled; [results/summary.json](results/summary.json) `affine_demos`)

| Row | Transform | Pearson | Spearman | Bias | CCC |
|---|---|---:|---:|---:|---:|
| SummEval consistency, GPT-4 | original | 0.575 | 0.504 | -1.006 | 0.371 |
| | judge + 1 | 0.575 | 0.504 | -0.006 | 0.572 |
| | judge scaled ×1.5 about human mean | 0.575 | 0.504 | -1.509 | 0.296 |
| HANNA coherence, ChatGPT | original | 0.560 | 0.447 | -1.679 | 0.185 |
| | judge + 1 | 0.560 | 0.447 | -0.679 | 0.414 |
| BiGGen, GPT-4-Turbo | original | 0.631 | 0.596 | -0.050 | 0.620 |
| | judge + 1 | 0.631 | 0.596 | +0.950 | 0.489 |

r and ρ never move; bias and CCC move in whichever direction the shift pushes them. A one-parameter recalibration removes the SummEval offset without changing r — the bias is real but fixable, which is why it must be measured separately.

## Connection to this repository

Exp 22 (FSC judge, r = 0.86, +0.91 points over-grading on 30 submissions) and the TMLR audit (−0.825 points, ICC(A,1) next to r) show the same pattern on our own data in both directions. Exp 52 shows it is not specific to VeriBench/FSC: it appears for GPT-4 and ChatGPT judges on public summarization and story benchmarks, and is absent (bias ≈ 0) on BiGGen — so it must be measured, not assumed either way.

## Caveats

- No new judge was run: the repo's rule requires frontier models for new judge runs and no paid API without Brando's yes. All judge scores are historical releases from the original papers (GPT-4/ChatGPT 2023, BiGGen 2024), labeled as such.
- Human references are averages of 3 raters (SummEval experts, HANNA mTurk) or BiGGen's released human score; human noise lowers r but cannot create a mean offset.
- Scales are nominally 1–5 everywhere except G-Eval fluency (1–3); prompts differ across datasets. These benchmarks test the metric claim, not the formal-spec judge.
- Spearman's monotone invariance is checked numerically only (not formalized in Lean).

## Reproduce

```bash
cd experiments/52_correlation_is_blind_to_offset_and_scale_external_judge_benchmarks_start_03Dec2026
bash scripts/fetch_data.sh          # pinned commits/revision; sha256 in results/data_SHA256SUMS
python3 scripts/analyze.py && python3 scripts/cluster_bootstrap.py && python3 scripts/simulate.py && python3 scripts/make_figure.py
cd ../.. && lake exe cache get && lake build CorrInvariance && lake env lean experiments/52_*/lean/check_axioms.lean
```

Harness: Python 3 (numpy, scipy, pandas, matplotlib; pingouin only for the ICC cross-check), Lean 4.22.0 + Mathlib v4.22.0. Author: Grok Bot executor for Brando, 12-03-2026. API spend: $0.
