# Exp 52 preregistration — correlation is blind to offset and scale: derivation, Lean proof, and external LLM-judge benchmarks

**TLDR:** Brando's handwritten question (12-03-2026): a judge can correlate highly with expert humans and still be systematically biased (our FSC judge overgrades in Exp 22, r = 0.86, +0.91 points). That is "obvious" from the definition of Pearson r, but examiners and reviewers may push back, so we (1) write the derivation, (2) machine-check it in Lean 4 + Mathlib, (3) sanity-check it numerically, and (4) show the pattern on *external*, public LLM-as-judge benchmarks whose human and judge scores are already released ($0 API, CPU only on SNAP skampere1).

Written 12-03-2026 ~17:50 PST, before any metric was computed on the external data. Only file schemas were inspected (column names, first row) to write the loaders.

## How this fits the project goal

This is a methodology check for how this repository scores the formal-spec (FSC) judge against human ratings: it justifies reporting absolute-agreement metrics (mean bias, ICC(A,1), Lin's CCC, Bland–Altman) next to Pearson/Spearman, as the TMLR audit already does. It does not predict Lean admission or prover success.

## Question

On public judge benchmarks outside VeriBench/FSC, do LLM judges show the same pattern as Exp 22: high correlation with human scores together with a systematic offset (mean bias) that correlation cannot see, so that absolute-agreement metrics (CCC, ICC(A,1)) are visibly lower than r?

## Data (frozen choice, all released by the original authors)

1. **SummEval + G-Eval-4** (Liu et al. 2023, github.com/nlpyang/geval `results/gpt4_*_detailed.json`): 1,600 summaries × 4 dimensions (coherence, consistency, fluency, relevance); human = SummEval expert average (1–5); judge = mean of the 20 sampled GPT-4 scores released per item. Note: G-Eval's fluency prompt uses a 1–3 scale while humans used 1–5; we keep it as a real-world scale-mismatch case and flag it, and it is excluded from the headline.
2. **BiGGen-Bench human_eval split** (Kim et al. 2024, HF `prometheus-eval/BiGGen-Bench-Results`, `human_eval`): 2,780 responses, human score 1–5; judges GPT-4, GPT-4-Turbo (04), Claude, Prometheus-8x7B (mean of its 5 samples), Prometheus-8x7B-BGB (mean of 5) — all on the same 1–5 rubric.
3. **HANNA** (Chhun et al. 2022/2024 TACL, github.com/dig-team/hanna-benchmark-asg `hanna_metric_scores_llm.csv`): 1,056 stories × 6 criteria, human = mean of 3 mTurk raters (1–5); headline judge = ChatGPT, prompt variant 1 (fixed in advance); variants 2–4 and the open-weight LLMs released there are sensitivity rows only.

No new judge is run. The project rule requires frontier models for any new judge run and no paid API without Brando's yes, so new inference is out of scope here; released historical judge scores are labeled with their original model.

## Metrics (per benchmark × dimension × judge)

Pearson r, Spearman ρ, mean bias (judge − human) with 95% percentile bootstrap CI (2,000 resamples of items, seed 0), MSE, ICC(A,1) (two-way, absolute agreement, single rater; McGraw & Wong), Lin's CCC, Bland–Altman 95% limits of agreement. Plus the "affine demo": r, ρ, bias and CCC after shifting the judge by +1 and scaling by ×1.5 around the human mean.

## Hypotheses, falsifiers, decision rule

- **H0 (math, deterministic):** r is exactly invariant to x → a + bx (b > 0) on every real data column (|Δr| < 1e-12), flips sign for b < 0, and Spearman is invariant to strictly increasing maps; mean bias and MSE are not. Lean proof must build with no `sorry`. Falsifier: any violation → bug.
- **H1 (external pattern):** in at least 2 of the 3 benchmarks there is at least one (dimension, judge) pair with Pearson r ≥ 0.5, |mean bias| ≥ 0.3 points with a bootstrap CI excluding 0, and CCC ≤ r − 0.1.
  Falsifier: fewer than 2 benchmarks show such a pair.
- **H2 (descriptive, how common):** report the share of all (dimension, judge) pairs with CI-excluding-0 bias, and the median gap r − CCC. No threshold; descriptive only.

**Decision rule:** if H1 holds, the defense/backup slide states "the correlated-but-biased pattern replicates on external judge benchmarks (list)" and the paper keeps reporting bias/ICC/CCC next to r. If H1 fails, we report that external judges in these datasets are calibrated in level, and the argument rests on the proof + our FSC data only.

## Known limitations (stated before results)

Human scores are averages of 3 (SummEval experts, HANNA mTurk) or 1 (BiGGen) raters, so human noise attenuates r but does not create a mean offset. Different judge prompts and scales across datasets. These benchmarks are not formal-spec judging; they test the metric claim, not the FSC judge.
