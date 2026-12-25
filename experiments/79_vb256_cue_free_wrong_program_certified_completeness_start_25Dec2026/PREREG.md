# Experiment 79 Pre-Registration — `N = 24` Real VB256 Cue-Matched, Lean-4.22 Wrong-Program-Certified Completeness & Soundness Benchmark

- **Date:** 12-25-2026 (America/Chicago)
- **Spend:** `$0.00` extra API spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high` via `cli_lanes.py`; `72` items × `2` modes × `3` models = `432` calls).
- **Motivation:** Directly closes the two remaining Reviewer-2 objections to Experiments 71, 75, and 76:
  1. **Zero semantic redundancy (100% Lean-4.22 wrong-program certified):** Every `wrong_prog_incomplete` (`y = 0`) item is accompanied by an explicit wrong Lean implementation `f_bug` proved in Lean 4.22.0 to **satisfy** `Post_weak f_bug` (`exp79_bug_passes_weak`) AND **violate** `Post_gold f_bug` at concrete input `x_bug` (`exp79_bug_fails_gold`), making semantic redundancy mathematically impossible.
  2. **Zero operator-delta shortcut (`max_abs_op_deltas = 0`):** Across all `72/72` items, `neg_count_delta = 0`, `conj_count_delta = 0`, `imp_count_delta = 0`, and `iff_count_delta = 0`. All three candidate variants (`equiv_rewrite`, `wrong_prog_incomplete`, `no_neg_unsound`) share the same conjunct-swapped surface template relative to `Post_gold`.

## 1. Frozen Bank & Round-1 Cue Gate (`results/bank79.json`, `results/cue_gate79.json`)
- **Tasks:** `N = 24` kernel-clean real VeriBench VB256 tasks across `7` domains (`14` MIT 6.858 `security`, `5` `easy`, `1` `humaneval`, `1` `finance`, `1` `gov_cert`, `1` `rfc`, `1` `crypto`; `16/24` brand-new vs Experiment 71).
- **Lean 4.22.0 verification:** All `24 × 5 = 120` theorems (`exp79_gold_holds`, `exp79_equiv`, `exp79_bug_passes_weak`, `exp79_bug_fails_gold`, `exp79_unsound_refuted`) verified in Lean 4.22.0 with axioms `⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Frozen Round-1 Nested-LOTO Cue Gate (computed before any LLM call):**
  - Constant baseline RPS: `0.2222`
  - `max_abs_op_deltas`: `{neg: 0, conj: 0, imp: 0, iff: 0}`
  - Gold-free nested-LOTO (`logreg` / `rf`): RPS `0.2224` (`AUROC 0.5378`) / `0.2258` (`AUROC 0.4709`) — **chance**
  - With-gold string-similarity nested-LOTO (`logreg` / `rf`): RPS `0.2264` (`AUROC 0.5642`) / `0.1919` (`AUROC 0.7274`)
  - With-gold full-lexical nested-LOTO (`logreg` / `rf`): RPS `0.2394` (`AUROC 0.5911`) / `0.1645` (`AUROC 0.8299`) — **18.7× harder than Exp 75 (`0.0088`)**; retained as the strict hard cue comparator in `H79a`.

## 2. Modes (Byte-Matched Wording — Zero Exp 75 `/Post`/`CANDIDATE` Confound)
- **`M1_equiv`** (no gold): Python source + candidate Lean 4 specification (proofs replaced by `sorry`), equivalence-instructed (`harmless logical rewrites or conjunct reorderings are acceptable`).
- **`M2`** (with gold): Byte-identical instruction + Python source + gold Lean 4 specification + candidate Lean 4 specification.

## 3. Pre-Registered Hypotheses & Decision Rules
All primary tests use task-level paired differences (`N = 24` tasks), `B = 10,000` task-cluster bootstrap 95% CIs, and exact/Monte-Carlo two-sided paired task sign-flip tests (`B_perm = 200,000`, seed `2026122579`) with Holm step-down correction (`m = 3` across models; joint `m = 6` also reported).
- **H79a (`M2` beats Constant AND Hard Full-Lexical RF Cue):** Confirmed if `≥ 2/3` models have `M2` RPS significantly lower than BOTH constant (`0.2222`) AND `loto_full_lexical_rf` (`0.1645`) at Holm `m = 3` `p < 0.05`.
- **H79b (Pure Gold Value `M2 - M1_equiv`):** Confirmed if `≥ 2/3` models achieve `M2` RPS significantly lower than `M1_equiv` at Holm `m = 3` `p < 0.05`.
- **H79c (Completeness vs Soundness Asymmetry on 100% Wrong-Program-Certified Defects):** In `M2`, test whether `wrong_prog_incomplete` detection rate (`p < 0.5`) is lower than `no_neg_unsound` detection rate (and higher RPS) via paired task-level sign-flip test (Holm `m = 3`).
