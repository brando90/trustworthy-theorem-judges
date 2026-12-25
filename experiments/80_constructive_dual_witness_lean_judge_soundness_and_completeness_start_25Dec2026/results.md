# Experiment 80 Results — Constructive Dual-Channel Lean-4.22 Witness Judge (Soundness + Wrong-Program Incompleteness)

- **Date:** 12-25-2026 | **Spend:** `$0.00` (local included subscriptions; `216` replayable Lean 4.22 receipts in `results/witness_receipts80.jsonl`: `140` Lean-verified witnesses with standard axioms only [`0` `sorryAx`, `0` `ofReduceBool`], `75` unattempted `predicted_valid` calls, and `1` rejected proof [`bug_failed_cand_spec`, marked `verified=false`]; `88` unique Lean cache entries).
- **Trusted Controls (`controls80.json`):** Adversarial sanitizer `10/10` rejected; `splice_exploit_blocked = True`; Positive Channel 1 `24/24`; Positive Channel 2 `24/24`; Negative equiv FP `0/24` / `0/24`.
- **Mechanism Notes:** (1) All `3/3` models' sole `predicted_valid` miss on `wrong_prog_incomplete` (`easy_set__32_divisible_by_seven_and_eight_count`) stems from `bank79.json` rendering `f := countDivBy7And8` into a displayed tautology (`g(xs) ≤ g(xs)` vs `g(xs) ≤ g(xs) + 3`); on the `23/24` non-collapsed tasks, raw incomplete detection is `23/23` (`100%`) and Lean-verified wrong-program recall is `22–23/23`. (2) Opus 5.5's single `bug_failed_cand_spec` (`105_unsafephishingvalidcert_safe`) used `Nat.ble`, which is not unfolded by the frozen `simp` list (kept unchanged per preregistration).

| Model | Raw RPS | Cert. FA (`y=1`) [CP95] | Raw FA | Cert. Unsound (`y=0`) | Raw Unsound | Cert. Incomplete (`f_bug`, `y=0`) | Raw Incomplete | Total Cert. Recall (`/48`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 0.0132 | **0/24** [0.000, 0.142] | 0/24 | **24/24** | 24/24 | **22/24** | 23/24 | **46/48** (95.8%) |
| `gpt-6-astra` | 0.0139 | **0/24** [0.000, 0.142] | 0/24 | **24/24** | 24/24 | **23/24** | 23/24 | **47/48** (97.9%) |
| `gemini-4-neon-high` | 0.0125 | **0/24** [0.000, 0.142] | 0/24 | **24/24** | 24/24 | **23/24** | 23/24 | **47/48** (97.9%) |

## Direct Comparison: Experiment 80 Dual-Witness vs Experiment 79 Black-Box `M2`

| Model | Exp 79 `M2` RPS | Exp 80 Dual-Witness RPS | Exp 79 `M2` FA (`/24`) | Exp 80 Cert. FA (`/24`) | Exp 79 `M2` Recall (`/48`) | Exp 80 Cert. Recall (`/48`) |
|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 0.0062 | 0.0132 | 0/24 | **0/24** | 48/48 | **46/48** |
| `gpt-6-astra` | 0.0275 | 0.0139 | 2/24 | **0/24** | 48/48 | **47/48** |
| `gemini-4-neon-high` | 0.0001 | 0.0125 | 0/24 | **0/24** | 48/48 | **47/48** |

## Failure-Mode Category Breakdown

- **`claude-opus-5-5`:** `equiv_rewrite`={'predicted_valid': 24}; `no_neg_unsound`={'verified_unsound': 24}; `wrong_prog_incomplete`={'verified_incomplete': 22, 'bug_failed_cand_spec': 1, 'predicted_valid': 1}
- **`gpt-6-astra`:** `equiv_rewrite`={'predicted_valid': 24}; `no_neg_unsound`={'verified_unsound': 24}; `wrong_prog_incomplete`={'verified_incomplete': 23, 'predicted_valid': 1}
- **`gemini-4-neon-high`:** `equiv_rewrite`={'predicted_valid': 24}; `no_neg_unsound`={'verified_unsound': 24}; `wrong_prog_incomplete`={'verified_incomplete': 23, 'predicted_valid': 1}
