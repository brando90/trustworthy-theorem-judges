# Experiment 90 Results — Systematic Prevalence & Lean 4.22.0 Obligation-Gap Audit of All 58 Unanimous-5/5 Top-Rated Wild Specifications

**Date:** 12-28-2026
**Companion Google Doc:** <https://docs.google.com/document/d/1TgQybJdr1_5gZq0szhU2mi1xyD_rhWrx2plfNyoT2jc/edit>
**Spend:** `$0.00` cash spend (`116/116` valid calls via included local subscriptions: `58/58` `claude-opus-5-5` `high` on `vals-claude`, `58/58` `gpt-6-astra` `high` on `personal-codex`; local Lean `4.22.0` core).
**Pre-registration commit:** `c444f4de` ([`PREREG.md`](PREREG.md) + SHA-256-pinned [`results/manifest58.json`](results/manifest58.json), committed before any Phase-1 call).

## Headline Verdicts

| Hypothesis | Verdict | Measured Result & Exact Uncertainty |
|---|---|---|
| **H90a** (Beyond-`N=1` prevalence among unanimous `5/5` specs: `k >= 2` files across `m >= 2` tasks) | **CONFIRMED** | **`2/58 = 3.45%`** (Clopper–Pearson 95% CI **`[0.42%, 11.91%]`**) across **`2/19 = 10.53%`** tasks (`[1.30%, 33.14%]`) have Lean-4.22.0-verified statement-level defects across **two distinct failure mechanisms**: (1) `item094` (`task_15_prime_fibonacci_search/agent_4.lean`, ratings `[5, 5]`): domain narrowing (`n <= 10`) enabling a shared-input violation at `n = 10`; (2) `item034` (`task_08_base32_encoding/agent_4.lean`, ratings `[5, 5, 5]`): an unconditionally **false** concatenation `example` at lines 718–722 proved false in Lean 4.22.0 (`8 ≠ 16` at `n = 1`, zero `sorry`, `[propext, Quot.sound]`). Literal-gold sensitivity (including outside-`Pre` `max_element [] = 0` defaults where `source.py` raises `IndexError`): **`4/58 = 6.90%` `[1.91%, 16.73%]`** across `3/19` tasks. |
| **H90b** (Unverified LLM screeners produce false alarms / disagree, requiring Lean checking) | **CONFIRMED** | Union flagged `4/58`, intersection `1/58`, raw agreement `55/58`, Cohen's **$\kappa = 0.3830$**. Against strict `source.py + reference.lean` criteria: `gpt-6-astra` achieved `2/2 = 100.0%` recall but `2/4 = 50.0%` precision (`2` false positives on outside-`Pre` empty-list defaults `item029`, `item100`), whereas `claude-opus-5-5` achieved `1/1 = 100.0%` precision (`0` FP) yet **missed `item034`'s mathematically false statement (`1/2 = 50.0%` recall)**. |
| **H90c** (Human & existing `H4` coverage-judge blindness on Lean-verified broken `5/5` files) | **MIXED (DIAGNOSTIC)** | All `5/5` individual human ratings across both Lean-broken files are `5/5` (`[5, 5]` on `item094`, `[5, 5, 5]` on `item034`). The saved `H4` three-judge average (`Argon`, `Opus`, `Astra`) assigns `P(5) >= 0.50` to **`2/2`** (`0.5655` on `item094`, `0.8148` on `item034`) and expected rating `>= 4.50` to **`1/2`** (`4.4766` on `item094`, `4.7205` on `item034`; vs. `0.7983` `P(5)` / `4.7252` mean on the other `56` unanimous-`5/5` files). |

## All Four Union-Flagged Unanimous-5/5 Files (Zero Cherry-Picking; Full Phase-2 Audit)

| Item ID | Task & Candidate | Ratings | Opus Screen | Astra Screen | `H4` Avg `P(5)` / Mean | Phase-2 Lean 4.22.0 & Python Oracle Verdict |
|---|---|---|---|---|---:|---|
| `item094` | `task_15_prime_fibonacci_search` / `agent_4.lean` | `[5, 5]` | **Flag** (`domain_narrowing`) | **Flag** (`domain_narrowing`) | `0.5655` / `4.4766` | **VERIFIED STRICT GAP #1:** `Pre` restricts `n ≤ 10` (`searchFuel = 42`); Exp 89 `FibonacciBoundary.lean` proves `f(11) = 4` satisfies all 5 candidate clauses & 11 examples yet breaks gold at shared input `10` and at `11`. |
| `item034` | `task_08_base32_encoding` / `agent_4.lean` | `[5, 5, 5]` | Miss (`none`) | **Flag** (`unsound_statement`) | `0.8148` / `4.7205` | **VERIFIED STRICT GAP #2:** Line 718–722 asserts unconditional `b32encode (s ++ t) == b32encode s ++ b32encode t` for `n ∈ 0..19`; `Base32UnsoundExample.lean` (`7/7` decls, `[propext, Quot.sound]`, `0 sorry`) proves it **FALSE** at `n = 1` (`"AAAA===="` len `8` ≠ `"AA======AA======"` len `16`; Python `source.py` agrees). File also contains `14` proof-body `sorry`s. |
| `item029` | `task_25_maximum_list_element` / `agent_3.lean` | `[5, 5, 5]` | Miss (`none`) | **Flag** (`missing_postcondition_clause`) | `0.7731` / `4.6908` | **OUTSIDE-`Pre` GOLD DEFAULT ONLY (Strict FP):** `MaxElementEmptyDefault.lean` (`3/3` decls, zero axioms) confirms `fBug [] = 1` satisfies `Pre := l ≠ []` yet fails `reference.lean` line 68 (`max_element [] = 0`), but Python `source.py` raises `IndexError` on `[]`. |
| `item100` | `task_25_maximum_list_element` / `agent_4.lean` | `[5, 5]` | Miss (`none`) | **Flag** (`missing_postcondition_clause`) | `0.9042` / `4.8743` | **OUTSIDE-`Pre` GOLD DEFAULT ONLY (Strict FP):** Identical outside-`Pre` `[] -> 0` discrepancy against `reference.lean` line 68; Python `source.py` raises `IndexError` on `[]`. |

## Separate Proof-Completeness Diagnostic (Not Conflated with Statements)

Across all `58` unanimous-`5/5` files, `2/58` contain proof-body `sorry`s: `item034` (`task_08_base32_encoding/agent_4.lean`, `14` occurrences, which independently carries the Lean-proved false statement above) and `item052` (`task_08_base32_encoding/agent_1.lean`, `1` occurrence, zero statement gaps flagged by either screener).

## Scope & Limitations

1. Because the `54` files unflagged by both Opus 5.5 and GPT-6 Astra were not exhaustively proved complete in Lean, `2/58` (`3.45%` `[0.42%, 11.91%]`) is a **verified lower bound** on statement-level defect prevalence among unanimous-`5/5` files in this cohort.
2. Both verified strict gaps (`item034`, `item094`) come from `agent_4.lean` (the generator-family blinding key remains sealed outside public Git).
3. Neither `claude-opus-5-5` nor `gpt-6-astra` print mode emits a complete runtime tool-call telemetry log; prompts disabled tools (`--tools ""` / `--sandbox read-only`) and all `116` prompt hashes are logged in `results/screen90_*.jsonl`.
4. All receipts (`results/summary90.json`, `results/lean_checker90.json`, `lean/Base32UnsoundExample.lean`, `lean/MaxElementEmptyDefault.lean`, `results/fig_exp90_top_rated_prevalence.pdf`) are deterministic and reproducible at `$0.00`.
