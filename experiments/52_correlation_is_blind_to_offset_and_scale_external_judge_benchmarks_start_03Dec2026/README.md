# Exp 52 — correlation is blind to offset and scale (derivation, Lean proof, external judge benchmarks)

**TLDR:** Answers Brando's 12-03-2026 handwritten question: is "high correlation but systematically biased" worth showing beyond the definition? Yes — proven in Lean 4 + Mathlib ([lean/CorrInvariance.lean](lean/CorrInvariance.lean), no `sorry`), derived in [DERIVATION.md](DERIVATION.md), and shown on 3 public LLM-judge benchmarks with released scores (-- API). Status: **completed 12-03-2026**; H1 SUPPORTED (SummEval and HANNA show r ≈ 0.5–0.6 with 0.7–1.7-point bias; BiGGen biases are small, -0.21 to +0.14, at similar r). See [results.md](results.md), [PREREG.md](PREREG.md), backup slide [SLIDE.md](SLIDE.md).

Layout: `scripts/` (fetch, analyze, cluster bootstrap, simulation, figure), `lean/` (proof + axiom audit; library `CorrInvariance` in the root `lakefile.toml`), `results/` (metrics.csv, summary.json, cluster_bootstrap.csv, simulation.json, figure, Lean axiom output), `data/` (downloaded, gitignored).

> **Numbering note (12-07-2026):** Exp 51's `PREREG.md` once reserved the name "Experiment 52" for its unbuilt natural-spec study. In this repo **Exp 52 means only this experiment** (correlation is blind to offset and scale). The unbuilt study is called "the Exp 51 natural-spec section". No result number changed. (AT-3896)
