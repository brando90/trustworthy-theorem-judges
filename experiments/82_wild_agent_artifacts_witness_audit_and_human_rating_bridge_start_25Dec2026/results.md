# Experiment 82 Results — Real Wild Agent-Generated Lean Artifacts: Reference-Free Witness Audit & Human-Rating Bridge

- **Date:** 12-25-2026 | **Spend:** `$0.00` (Stage A: `100/100` wild artifacts [`5` `sorry`, `1` vacuous `: True`, `98` `native_decide`]; Stage B: `96/96` valid reference-free calls across 3 frontier companies on stratified `N = 32` wild slice: `16` low-rated `mean <= 4.0` vs `16` `5.0` controls [`4/16` same-task + `12/16` random-task]).
- **Scope Disclosure (`AMENDMENT_01`):** Stage B flags combine deterministic structural defects (`9/29` flags, incl. `item034` proof-`sorry` on a `5.0` statement-only FSC item) and `ast.literal_eval` Python-literal syntax checks (`20/29` flags; not full Lean kernel compilation); `29/32` files were middle-truncated at `14,000` chars (`313/830` theorems omitted); `Unflagged` includes `4` Astra raw-defective replies failing literal parsing.
- **Verdicts:** `H82a`=NOT_CONFIRMED, `H82b`=NOT_CONFIRMED.

| Model | Low-Rated (`≤4.0`) Flagged (Struct.+Lit.) | High-Rated (`5.0`) Flagged | Fisher `p` (Holm) | Mean Human (Flagged vs Unflagged) | `ΔHuman` (Holm `p`) |
|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 5/16 | 2/16 | 0.3944 | 3.214 vs 4.28 | -1.066 (0.0583) |
| `gpt-6-astra` | 7/16 | 7/16 | 0.6388 | 3.869 vs 4.185 | -0.316 (0.2412) |
| `gemini-4-neon-high` | 6/16 | 2/16 | 0.3300 | 2.938 vs 4.417 | -1.479 (0.0068) |
