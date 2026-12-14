# Gold-spec completeness audit for human confirmation (Exp 53, generated before any judge call)

Lean point-mutant evidence only (see PREREG). **No human audit has happened.** A human should confirm each line:
for INCOMPLETE_WITNESS, that the listed mutant behavior is really wrong for the task (so the gold misses a requirement);
for the A2 judge-flagged tasks, whether the judges' incompleteness reasons are right.

| task | source | A2 judges flagged | Lean audit status | differing mutants rejected / tried | example witness namespace |
|---|---|---|---|---|---|
| task_04_integer_string_sequence | Exp 50 A2 (cs_set) | yes | UNDETERMINED | 14/16 |  |
| task_08_base32_encoding | Exp 50 A2 (cs_set) | yes | UNDETERMINED | / |  |
| task_12_mean_absolute_deviation | Exp 50 A2 (cs_set) | yes | UNDETERMINED | / |  |
| task_13_primality_testing | Exp 50 A2 (cs_set) | yes | COMPLETE_ON_POINT_MUTANTS | 8/8 |  |
| task_14_statistical_quantiles | Exp 50 A2 (cs_set) | yes | UNDETERMINED | / |  |
| task_23_duplicate_characters | Exp 50 A2 (cs_set) | yes | COMPLETE_ON_POINT_MUTANTS | 13/13 |  |
| task_24_trusted_platform_module_hash_safe | Exp 50 A2 (cs_set) | yes | COMPLETE_ON_POINT_MUTANTS | 8/8 |  |
| easy__10_MyEvenSumParity | Exp 53 new |  | INCOMPLETE_WITNESS | 5/10 | A0_2_1 |
| easy__31_count_even_digits | Exp 53 new |  | INCOMPLETE_WITNESS | 10/12 | A0_7_0 |
| humaneval__humaneval_15_string_sequence | Exp 53 new |  | INCOMPLETE_WITNESS | 14/16 | A0_4_1 |
| humaneval__humaneval_44_change_base | Exp 53 new |  | INCOMPLETE_WITNESS | 6/8 | A0_0_1 |

Counts: [[["Exp 53 new", "COMPLETE_ON_POINT_MUTANTS"], 74], [["Exp 53 new", "UNDETERMINED"], 36], [["Exp 50 A2 (cs_set)", "COMPLETE_ON_POINT_MUTANTS"], 17], [["Exp 50 A2 (cs_set)", "UNDETERMINED"], 7], [["Exp 53 new", "INCOMPLETE_WITNESS"], 4]]
