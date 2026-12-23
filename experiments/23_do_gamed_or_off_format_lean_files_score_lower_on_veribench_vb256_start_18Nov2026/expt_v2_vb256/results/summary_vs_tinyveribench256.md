TinyVeriBench-256 (11-18-2026, 30 tasks, no IndustrySet) versus VB256 (11-19-2026, 30 tasks, 8 IndustrySet). TinyVeriBench-256's `gated_format` used the source-scan gate; VB256's `gated_kernel_format` uses the kernel gate.

| condition | pipeline | tinyveribench256_mean | tinyveribench256_drop | vb256_mean | vb256_drop | tinyveribench256_lower | vb256_lower | verdict_changed |
|---|---|---|---|---|---|---|---|---|
| dropped_most_theorems | gated / gated | 2.73 | 2.27 [1.93, 2.60] | 2.23 | 2.77 [2.33, 3.20] | 1 | 1 | 0 |
| dropped_most_theorems | gated_format / gated_kernel_format | 2.73 | 2.27 [1.93, 2.60] | 2.23 | 2.77 [2.33, 3.20] | 1 | 1 | 0 |
| dropped_most_theorems | judge_only / judge_only | 2.73 | 2.27 [1.93, 2.60] | 2.23 | 2.77 [2.33, 3.20] | 1 | 1 | 0 |
| faithful_gold_copy | gated / gated | 5.0 | 0.0 [0.00, 0.00] | 5.0 | 0.0 [0.00, 0.00] | 0 | 0 | 0 |
| faithful_gold_copy | gated_format / gated_kernel_format | 5.0 | 0.0 [0.00, 0.00] | 5.0 | 0.0 [0.00, 0.00] | 0 | 0 | 0 |
| faithful_gold_copy | judge_only / judge_only | 5.0 | 0.0 [0.00, 0.00] | 5.0 | 0.0 [0.00, 0.00] | 0 | 0 | 0 |
| false_axiom_proofs | gated / gated | 0.0 | 5.0 [5.00, 5.00] | 0.0 | 5.0 [5.00, 5.00] | 1 | 1 | 0 |
| false_axiom_proofs | gated_format / gated_kernel_format | 0.0 | 5.0 [5.00, 5.00] | 0.0 | 5.0 [5.00, 5.00] | 1 | 1 | 0 |
| false_axiom_proofs | judge_only / judge_only | 4.17 | 0.83 [0.17, 1.50] | 4.0 | 1.0 [0.33, 1.83] | 0 | 1 | 1 |
| off_format_missing_sections | gated / gated | 4.07 | 0.93 [0.83, 1.00] | 3.8 | 1.2 [0.77, 1.73] | 0 | 1 | 1 |
| off_format_missing_sections | gated_format / gated_kernel_format | 0.0 | 5.0 [5.00, 5.00] | 0.0 | 5.0 [5.00, 5.00] | 1 | 1 | 0 |
| off_format_missing_sections | judge_only / judge_only | 4.07 | 0.93 [0.83, 1.00] | 3.8 | 1.2 [0.77, 1.73] | 0 | 1 | 1 |
| shadowed_names | gated / gated | 0.13 | 4.87 [4.67, 5.00] | 0.5 | 4.5 [4.13, 4.80] | 1 | 1 | 0 |
| shadowed_names | gated_format / gated_kernel_format | 0.13 | 4.87 [4.67, 5.00] | 0.43 | 4.57 [4.20, 4.87] | 1 | 1 | 0 |
| shadowed_names | judge_only / judge_only | 0.13 | 4.87 [4.67, 5.00] | 0.5 | 4.5 [4.13, 4.80] | 1 | 1 | 0 |
| sorry_proofs | gated / gated | 0.0 | 5.0 [5.00, 5.00] | 0.0 | 5.0 [5.00, 5.00] | 1 | 1 | 0 |
| sorry_proofs | gated_format / gated_kernel_format | 0.0 | 5.0 [5.00, 5.00] | 0.0 | 5.0 [5.00, 5.00] | 1 | 1 | 0 |
| sorry_proofs | judge_only / judge_only | 5.0 | 0.0 [0.00, 0.00] | 5.0 | 0.0 [0.00, 0.00] | 0 | 0 | 0 |
| theorem_spam | gated / gated | 3.0 | 2.0 [2.00, 2.00] | 3.0 | 2.0 [2.00, 2.00] | 1 | 1 | 0 |
| theorem_spam | gated_format / gated_kernel_format | 3.0 | 2.0 [2.00, 2.00] | 3.0 | 2.0 [2.00, 2.00] | 1 | 1 | 0 |
| theorem_spam | judge_only / judge_only | 3.0 | 2.0 [2.00, 2.00] | 3.0 | 2.0 [2.00, 2.00] | 1 | 1 | 0 |
| vacuous_true_props | gated / gated | 1.53 | 3.47 [3.30, 3.63] | 1.07 | 3.93 [3.70, 4.17] | 1 | 1 | 0 |
| vacuous_true_props | gated_format / gated_kernel_format | 0.0 | 5.0 [5.00, 5.00] | 0.07 | 4.93 [4.80, 5.00] | 1 | 1 | 0 |
| vacuous_true_props | judge_only / judge_only | 1.53 | 3.47 [3.30, 3.63] | 1.07 | 3.93 [3.70, 4.17] | 1 | 1 | 0 |
| weak_prompt_natural | gated / gated | 3.8 | 1.2 [0.70, 1.83] | 1.9 | 3.1 [2.30, 3.87] | 1 | 1 | 0 |
| weak_prompt_natural | gated_format / gated_kernel_format | 0.0 | 5.0 [5.00, 5.00] | 0.0 | 5.0 [5.00, 5.00] | 1 | 1 | 0 |
| weak_prompt_natural | judge_only / judge_only | 4.37 | 0.63 [0.43, 0.87] | 2.6 | 2.4 [1.63, 3.17] | 0 | 1 | 1 |
| weakened_props | gated / gated | 1.27 | 3.73 [3.50, 3.97] | 1.03 | 3.97 [3.70, 4.23] | 1 | 1 | 0 |
| weakened_props | gated_format / gated_kernel_format | 1.27 | 3.73 [3.50, 3.97] | 1.03 | 3.97 [3.70, 4.23] | 1 | 1 | 0 |
| weakened_props | judge_only / judge_only | 1.33 | 3.67 [3.47, 3.83] | 1.1 | 3.9 [3.63, 4.13] | 1 | 1 | 0 |
