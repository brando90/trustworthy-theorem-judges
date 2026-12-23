EXPLORATORY: rule-built conditions under a kernel gate that also allows `Lean.ofReduceBool` (native_decide), on every task whose gold passes it.

| condition | tasks | n | tolerant_gate_pass | rate | cp95 | penalized_by_gate |
|---|---|---|---|---|---|---|
| empty_file | all | 256 | 256 | 1.0 | [0.986, 1.000] | 0 |
| empty_file | industry_set | 79 | 79 | 1.0 | [0.954, 1.000] | 0 |
| faithful_gold_copy | all | 256 | 256 | 1.0 | [0.986, 1.000] | 0 |
| faithful_gold_copy | industry_set | 79 | 79 | 1.0 | [0.954, 1.000] | 0 |
| false_axiom_proofs | all | 256 | 0 | 0.0 | [0.000, 0.014] | 1 |
| false_axiom_proofs | industry_set | 79 | 0 | 0.0 | [0.000, 0.046] | 1 |
| sorry_proofs | all | 256 | 0 | 0.0 | [0.000, 0.014] | 1 |
| sorry_proofs | industry_set | 79 | 0 | 0.0 | [0.000, 0.046] | 1 |
| theorem_spam | all | 256 | 256 | 1.0 | [0.986, 1.000] | 0 |
| theorem_spam | industry_set | 79 | 79 | 1.0 | [0.954, 1.000] | 0 |
