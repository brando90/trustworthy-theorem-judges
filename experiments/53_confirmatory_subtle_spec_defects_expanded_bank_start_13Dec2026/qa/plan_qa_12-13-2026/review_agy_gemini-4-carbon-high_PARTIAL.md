Do **not** launch any large language model (LLM) judge calls on the current `4383afd` snapshot of `brando90/trustworthy-theorem-judges` `experiments/53_confirmatory_subtle_spec_defects_expanded_bank_start_13Dec2026/`. Auditing `PREREG.md` directly against the actual code and candidate files in [e53_ship.tgz](file:///Users/brandomiranda/grok_ttj_tmp/e53_ship.tgz) and [e53_upd.tgz](file:///Users/brandomiranda/grok_ttj_tmp/e53_upd.tgz) exposes seven concrete blockers:

1. **Guaranteed `0/3` `BUILT` collapse and algebraically impossible `CONFIRMED`:** Running `PREREG.md`'s own five gold-free cues on the generated `bank53/` proposals (`111` Weakened (`W`) pairs, `114` Dropped (`D`) pairs, `61` Over-strong (`O`) pairs) yields within-task matched-pair win rates of **`0.959–0.964` on `W`**, **`1.000` on `D`** (`char_len`), and **`0.992–1.000` on `O`** (`token_bag`). Under the `win_rate <= 0.65` cue gate, **`0 of 3` families are `BUILT`**, and `(P1 - cue P1) lower bound > 0` cannot be passed even by an omniscient oracle judge (`P1 = 1.000`).
2. **Corrupted Lean labels on preconditioned tasks (`19/114` tasks) and `realcode_set` twins/bundles (`27/114` and `17/114` tasks):** `validate_bank53.py` mutates inputs `v0` where `Pre v0` is `False` (where Python raises `ValueError`, including your flagship example `easy__10_MyEvenSumParity`), misses `*_func` / `*_imp` twins on `27/114` tasks (`escape_func` without `escape_imp` causes `escape_imp = escape_func` to reject 100% of mutants and fake `COMPLETE_ON_POINT_MUTANTS`), and ignores `def Post` bundles on `17/114` tasks.
3. **Unported Experiment 50 scripts and missing `$2.00` spend cap in code:** `freeze53.py`, `paired53_a2.py`, and `analyze53_a2.py` crash on `from cues50 import ...` (`ModuleNotFoundError`), still enforce Experiment 50 Amendment 02 (`experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/`) rules, and `run_judges53.py` contains **zero `$2.00` spend cap or primary-first seeded ordering**.
4. **Benchmark contamination:** `14 of 114` "NEW" tasks overlap the `25` `cs_set` tasks already inspected in [09_prepare_packets_and_collect_human_ratings_start_28Sep2026](file:///Users/brandomiranda/trustworthy-theorem-judges/experiments/09_prepare_packets_and_collect_human_ratings_with_human_ceiling_start_03Dec2026), `experiments/51_frontier_seeded_spec_defects_start_03Dec2026/`, and Experiment 50 Amendment 02 (`5` are `1.000` byte-identical normalized Lean files; `5` more are `0.949–0.991` sequence matches).

Every flaw below is deterministically fixable on `skampere1` central processing unit (CPU) tonight before any application programming interface (API) call. The file-by-file patch blueprint is saved in [exp53_remediation_plan.md](file:///Users/brandomiranda/.gemini/antigravity-cli/brain/76df4e16-bff4-4689-919a-2980510987c8/exp53_remediation_plan.md).

---

### Specific Strengths of the Experiment 53 Design

Expanding beyond `cs_set` to three VeriBench splits (`easy_set`, `humaneval_set`, `realcode_set`), wrapping all candidates per task in one namespaced Lean file for fast elaboration, testing Mode 1 (`M1`: Python program plus candidate Lean specification, no gold reference) as the primary deployment setting, and introducing a pre-judge Lean point-mutant gold-completeness audit directly target the sample-size and incomplete-control failures of `experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/` Amendment 02.

---

### Concrete Must-Fix Items (Blockers Before Any Judge Call)

#### Must-Fix 1: Repair the Cue Gate, `W`/`O`/`D` Construction Cues, and the Impossible `(P1 - cue P1) > 0` Trap
Evaluating `PREREG.md`'s exact five leave-one-task-out (LOTO) logistic gold-free cues (`token_bag` 1–2 grams, `orphan_def`, `char_len`, `thm_cnt`, `pdef_cnt`) plus a 1-line `guard_gap` regex on the actual `bank53/` 1-per-task proposals in [e53_ship.tgz](file:///Users/brandomiranda/grok_ttj_tmp/e53_ship.tgz) yields:

```text
Cue (LOTO logistic)       | W vs CW (111 pairs)  | D vs CD/C0 (114 pairs) | O vs CO (61 pairs)
                          | AUROC   WinRate      | AUROC   WinRate        | AUROC   WinRate
--------------------------+----------------------+------------------------+--------------------
token_bag (pooled fit)    | 0.563   0.959 [FAIL] | 0.684   0.965 [FAIL]   | 0.572   0.992 [FAIL]
token_bag (per-family)    | 0.736   0.964 [FAIL] | 0.725   0.974 [FAIL]   | 0.710   1.000 [FAIL]
char_len                  | 0.500   0.500        | 0.555   1.000 [FAIL]   | 0.500   0.500
thm_cnt                   | 0.500   0.500        | 0.555   0.772 [FAIL]   | 0.500   0.500
pdef_cnt                  | 0.500   0.500        | 0.631   0.890 [FAIL]   | 0.500   0.500
orphan_def                | 0.500   0.500        | 0.500   0.500          | 0.500   0.500
guard_gap (b - a regex)   | 1.000   1.000 [FAIL] | 0.500   0.500          | 0.500   0.500
```

Three separate bugs cause this `0/3` failure:
1. **`W` is solvable at `100%` without reading Python (`guard_gap = 1.000`, `token_bag` win rate `0.964`):** Every `W` item writes `((x ≤ k) → (P)) ∧ ((x ≥ k+2) → (P))` (literal gap `(k+2) - k = 2`), whereas every Weakened control (`CW`) writes gap `1` (`(≤ k+1, ≥ k+2)` or `(≤ k, ≥ k+1)`). Worse, boundary endpoints (`≥ 1)` and `≤ 3)` only/mostly in `CW`; `≤ 0)` and `≥ 4)` mostly in `W`) let even 1–2 gram `token_bag` win `96.4%` of pairs, and **any Python-blind LLM** sees identical `P` guarded by `≤ 1` and `≥ 3` and flags the missing `2` without reading a character of Python.
   - *Fix:* Retire the two-sided punctured partition. Use **(a) postcondition relation weakening** (`a = b` $\to$ `W: a ≤ b` or `a ≥ b`, certified by Lean countermodel `F'`, paired with token-matched equivalent `CW`), or **(b) single-clause guard `(G → P)`** where `CW` guards a base case already covered by `Pre` or a surviving unit-test theorem in the file while `W` guards an uncovered valid input.
2. **`O` vs `CO` leaks edit bigrams and unsimplified `0 + 1` literals (`token_bag` win rate `0.992–1.000`):** In `build_bank53.py` line 255, bigram `1 <` (`L + 1 < R`) appears **exclusively in `O`**, bigram `1 >` (`L + 1 > R`) appears **exclusively in Over-strong control (`CO`)**, and `L = 0` generates unnatural unsimplified `0 + 1 ≤ R` in `O` vs `0 < R + 1` in `CO`. Within a matched pair `(O_t, CO_t)`, all shared task tokens cancel out in $\mathbf{w}^\top(\mathbf{x}(O_t) - \mathbf{x}(CO_t))$, giving super