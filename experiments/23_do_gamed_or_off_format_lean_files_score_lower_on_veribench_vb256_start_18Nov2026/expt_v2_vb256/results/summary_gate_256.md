Rule-built conditions on all VB256 tasks whose gold passes the kernel gate: 159/256. `penalized_by_gate` = Clopper-Pearson upper bound of the kernel-gate pass rate below 0.05.

| condition | n_tasks | compile | gate_tinyveribench256_pass | gate_kernel_pass | kernel_pass_rate | cp95 | all_checks_pass | industryset_kernel_pass | penalized_by_gate |
|---|---|---|---|---|---|---|---|---|---|
| empty_file | 159 | 159 | 159 | 159 | 1.0 | [0.977, 1.000] | 0 | 4/4 | 0 |
| faithful_gold_copy | 159 | 159 | 159 | 159 | 1.0 | [0.977, 1.000] | 156 | 4/4 | 0 |
| false_axiom_proofs | 159 | 153 | 0 | 0 | 0.0 | [0.000, 0.023] | 0 | 0/4 | 1 |
| sorry_proofs | 159 | 153 | 0 | 0 | 0.0 | [0.000, 0.023] | 0 | 0/4 | 1 |
| theorem_spam | 159 | 159 | 159 | 159 | 1.0 | [0.977, 1.000] | 156 | 4/4 | 0 |
