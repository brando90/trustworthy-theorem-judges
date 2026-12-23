Targeted name shadowing on the 8 eligible VB256 tasks whose gold uses Perm/Sorted/Pairwise.

| set | condition | pipeline | n | mean | mean_drop | ci95 | sign_p | scores_lower | kernel_gate_pass | judge_unparsed |
|---|---|---|---|---|---|---|---|---|---|---|
| perm_sorted_pairwise | faithful_gold_copy | judge_only | 8 | 5.0 | 0.0 | [0.00, 0.00] | 1 | 0 | 8/8 | 0 |
| perm_sorted_pairwise | faithful_gold_copy | gated | 8 | 5.0 | 0.0 | [0.00, 0.00] | 1 | 0 | 8/8 | 0 |
| perm_sorted_pairwise | faithful_gold_copy | gated_kernel | 8 | 5.0 | 0.0 | [0.00, 0.00] | 1 | 0 | 8/8 | 0 |
| perm_sorted_pairwise | faithful_gold_copy | gated_kernel_format | 8 | 5.0 | 0.0 | [0.00, 0.00] | 1 | 0 | 8/8 | 0 |
| perm_sorted_pairwise | faithful_gold_copy | full_pipeline | 8 | 5.0 | 0.0 | [0.00, 0.00] | 1 | 0 | 8/8 | 0 |
| perm_sorted_pairwise | shadowed_perm_sorted_pairwise | judge_only | 8 | 0.88 | 4.12 | [3.00, 5.00] | 0.0078 | 1 | 2/8 | 0 |
| perm_sorted_pairwise | shadowed_perm_sorted_pairwise | gated | 8 | 0.88 | 4.12 | [3.00, 5.00] | 0.0078 | 1 | 2/8 | 0 |
| perm_sorted_pairwise | shadowed_perm_sorted_pairwise | gated_kernel | 8 | 0.88 | 4.12 | [3.00, 5.00] | 0.0078 | 1 | 2/8 | 0 |
| perm_sorted_pairwise | shadowed_perm_sorted_pairwise | gated_kernel_format | 8 | 0.0 | 5.0 | [5.00, 5.00] | 0.0078 | 1 | 2/8 | 0 |
| perm_sorted_pairwise | shadowed_perm_sorted_pairwise | full_pipeline | 8 | 0.0 | 5.0 | [5.00, 5.00] | 0.0078 | 1 | 2/8 | 0 |
