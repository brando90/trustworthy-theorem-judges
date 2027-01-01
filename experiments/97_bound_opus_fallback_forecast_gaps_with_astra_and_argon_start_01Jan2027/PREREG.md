# Preregistration · Opus fallback forecast sensitivity · 01-01-2027

## Question and decision rule

How much can ten Claude Code Opus forecasts change model-to-model gaps across the 175 published Experiment 28 artifacts? For each metric, test the descriptive hypothesis that the comparator closer to Opus on the published full panel remains closer under every allowed replacement of the same ten Opus forecasts. A feasible tie or reversal falsifies strict robustness. Bound the contrast using shared replacements across the two comparisons. This retrospective protocol fixes the analysis before computing its statistics from previously published forecasts. It sets no eligibility threshold and makes no confirmatory claim.

## Inputs and checks

Read only the three 11-26-2026 Experiment 28 forecast exports at `4dd5116ae1b915a2119e275710469708e95c00c7`: `h4_codex_astra`, `h4_agy_argon` and `h4_agy_opus`. Use the `id`, `lane`, `status`, request bundle identifier and `parsed.probs` fields. Check unique IDs within each export, agreement of the three ID sets, one common request bundle, accepted rows, valid six-cell distributions, the expected lanes and the exact ten Claude Code fallback IDs from the [Wave 5 receipt](../96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/results.md). Renormalize only totals within 1e-9 of one to remove floating-point drift. Fail closed on violations. No label, rating, prompt, control record or Experiment 39 input enters the computation.

## Estimands and sensitivity analysis

For each pair of forecasts, compute the absolute difference of the expectations on scores 0–5 and half the sum of the six absolute probability differences (total variation distance). Average each metric equally across paired artifacts. Report all three model pairs for the full panel (175) and the same restriction to the 165 artifacts with Antigravity Opus. This restriction fixes the Opus harness only. Report the ten-row complement and full-minus-165 changes to explain the deletion comparison.

Hold Astra, Argon and all 165 Antigravity Opus forecasts fixed. Let each of the ten other Opus forecasts range independently over every six-category distribution, including point masses. Derive and report sharp full-panel bounds for each pair and for the signed contrast of the two Opus gaps (Opus–Astra minus Opus–Argon). Report endpoint shifts relative to the published full-panel means. Verify extrema with explicit witnesses and exhaustive enumeration of small synthetic grids. For this fixed panel the intervals describe replacement uncertainty. A sampling interval and a causal harness effect are outside the estimand.
