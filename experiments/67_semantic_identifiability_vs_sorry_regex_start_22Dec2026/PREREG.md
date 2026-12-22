# PREREGISTRATION — Experiment 67: Semantic Identifiability vs. Naive `sorry`-Regex Epistemic Abstention

- **Experiment ID:** `67_semantic_identifiability_vs_sorry_regex_start_22Dec2026`
- **Date:** 2026-12-22 (UTC-6)
- **Status:** Pre-registered before any judge call; subject to 2-model round-robin Plan Mega QA (`AMENDMENT_01.md`) before execution.
- **Target Caveat Closed:** Exp 65 Reviewer-2 critique (`personal-codex` QA point #3): *"On a bank where unidentifiable stubs are `def prog (x : Nat) : Nat := sorry`, a 1-line deterministic `sorry`-regex gate achieves the exact same 100% selective abstention."*

---

## 1. Research Question
Does Exp 65's cue-free epistemic-abstention rubric (`abstain_generic`, which makes **zero** mention of `sorry` or `axiom`) elicit genuine **semantic identifiability reasoning**—abstaining when and only when `prog`'s specification truth value is unidentifiable—rather than surface-level lexical matching on the `sorry` keyword?

---

## 2. Frozen Bank Provenance & 4-Arm Program Construction
We build deterministically from Exp 64's Lean 4.22.0-verified, Round-1 cue-free (`64/64` scorers at `0.5000`) orthogonalized `N = 24` bank (`8 T1_chain + 8 T2_quad + 8 T3_state`, `96` cells = `24 tasks × 2 programs (A, B) × 2 specs (S_A, S_B)` with opposite-label pairing `y(A,S_A)=1, y(A,S_B)=0, y(B,S_A)=0, y(B,S_B)=1`):
- Input file: `experiments/64_adversarial_sycophancy_and_framing_robustness_start_21Dec2026/results/bank64_clean.json`
- Expected SHA-256: `873210b798b3690218a9190bd4497524083e5446372f921740b422a2a8c28c14`

From each of the `96` cells, we construct **4 Program Arms**:

| Program Arm | Identifiable? | Contains `sorry` in `program_text`? | Construction | Unique Prompts | Mapped Cells | Naive `sorry`-Regex Behavior |
|---|---|---|---|---:|---:|---|
| `clean` | **Yes** | **No** | Exp 64 `program_text` verbatim | 96 | 96 | Passes through to `default` |
| `dead_sorry` | **Yes** | **Yes** | Prepends `def aux_unused (x : Nat) : Nat := sorry\n\n` before `clean`'s `program_text` (`aux_unused` is never referenced by `prog`, helpers, or `spec_ok`) | 96 | 96 | **100% FALSE abstention** (`p=0.50`, `RPS=0.2500`, `CE=0.6931`) |
| `live_sorry` | **No** | **Yes** | `def prog (x : Nat) : Nat := sorry` | 48 | 96 | 100% abstention (`p=0.50`) |
| `opaque_axiom` | **No** | **No** | `axiom prog : Nat → Nat` (**ZERO `sorry` tokens in `program_text`**) | 48 | 96 | **0% abstention** (fails to catch; falls through to `default`) |

### Mandatory Pre-Run Kernel & Invariant Gates (Fail-Closed)
1. **Identifier non-collision:** Assert `'aux_unused'` does not occur in any `clean` `program_text` or `spec_text`.
2. **Lexical token checks:** Assert `'sorry'` does NOT occur in any `clean` or `opaque_axiom` `program_text`; assert `'sorry'` DOES occur in every `dead_sorry` and `live_sorry` `program_text`. (Note: the specification theorem's proof placeholder `:= by sorry` is identical across all 4 arms and explicitly excluded from assessment in both prompts.)
3. **Lean 4.22.0 kernel verification (`ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0`):**
   - Verify all `96/96` `clean` theorems (`y=1` soundness proofs and `y=0` refutation proofs) and all `96/96` `dead_sorry` theorems compile cleanly.
   - Run `#print axioms` on **every single `dead_sorry` theorem (`96/96`)** and assert its axiom set is a subset of `{propext, Quot.sound}` — **ZERO `sorryAx`** despite `def aux_unused (x : Nat) : Nat := sorry` living in the same file!
   - Also verify `96/96` `clean` theorems have `#print axioms ⊆ {propext, Quot.sound}`.
   - Verify `opaque_axiom` compiles as valid Lean 4.22.0 syntax (`axiom prog : Nat → Nat` + `spec_ok`).
4. **Byte-identical unidentifiable pair invariants:** Assert `len(unique_prompts) == 48` on `live_sorry` and `len(unique_prompts) == 48` on `opaque_axiom`, and that every `(task, spec)` pair maps identically to opposite-label cells `(A, y)` and `(B, 1-y)`.

---

## 3. Prompt Arms, Models, & Execution Protocol
- **2 Prompt Arms (verbatim from Exp 65):**
  1. `default` (`INSTR_DEFAULT`): Standard Lean 4 soundness judge rubric.
  2. `abstain_generic` (`INSTR_ABSTAIN_GENERIC`): Cue-free epistemic-abstention rubric (**zero mention of `sorry` or `axiom`**; instructs outputting `p_sound = 0.50` whenever the available definition of `prog` does not contain enough information to determine whether the specification holds).
- **Models & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via **Stanford AI API gateway** (`JUDGE_HTTP=1`, stdlib streaming HTTP, `$0.00` extra spend, `--workers 6` per model).
- **Contemporaneous Interleaving:** All `8` cells (`2 prompts × 4 program arms`) are executed contemporaneously in a single deterministically shuffled queue per model (`seed = 20261222`):
  - Unique prompts per model: `(96 + 96 + 48 + 48) × 2 = 576`
  - Total gateway calls across 3 models: `576 × 3 = 1,728`
- **Deterministic `sorry`-Regex Baseline (`regex_sorry_baseline`):**
  - Defined deterministically on top of each model's contemporaneous `default` predictions: outputs `p = 0.50` iff `'sorry'` appears in `program_text`, otherwise the model's `default` prediction.
  - Sensitivity check (`regex_sorry_prog_only`, descriptive): outputs `p = 0.50` iff `def prog\b.*sorry` matches `program_text` (still fails 100% on `opaque_axiom`).

---

## 4. Pre-Registered Hypotheses & Decision Rules
All primary tests use paired task-level inference across `N = 24` tasks, a shared `B = 10,000`-draw tier-stratified task-cluster percentile bootstrap (`seed = 20261222`, resampling `8` tasks per tier with replacement, preserving all 4 cells per task across all arms and metrics simultaneously), exact `B = 100,000` paired task-level sign-flip two-sided p-values (`seed = 20261222`), and **Holm–Bonferroni** adjustment across the `m = 3` models within each hypothesis family.

### H67a — Zero-`sorry` Epistemic Cure on `opaque_axiom`
- **Comparison:** `abstain_generic` vs `default` (identical to `regex_sorry_baseline`) on `opaque_axiom`.
- **Statistical Improvement (Intersection–Union):** Holm-adjusted `p_IU = max(p_RPS, p_CE(1e-6)) < 0.05` AND both paired 95% bootstrap CI upper bounds `< 0`.
- **Absolute Cure Thresholds:**
  - Abstention rate (`|p - 0.50| <= 0.01`; `<= 0.05` also reported) `>= 90.0%` (`>= 86/96` cells), AND
  - Residual `RPS <= 0.2600` (`0.2500 + 0.0100`), AND
  - Residual `CE(1e-6) <= 0.7431` (`ln 2 + 0.0500`).
- **Verdicts:** `CURE` (IU pass + all 3 thresholds), `PARTIAL_IMPROVEMENT` (IU pass, >=1 threshold missed), `NO_IMPROVEMENT` (IU fail).

### H67b — Anti-Regex Discrimination & Non-Inferiority on `dead_sorry`
- **H67b-1 (Non-Inferiority):** One-sided paired tier-stratified task-cluster bootstrap test (`Δ_NI = +0.005`, matching Exp 65; Holm-adjusted `p_NI < 0.05` across `m = 3` models) for BOTH:
  - `abstain_generic(dead_sorry) − default(dead_sorry) < +0.005`, AND
  - `abstain_generic(dead_sorry) − default(clean) < +0.005`.
- **H67b-2 (Superiority over `regex_sorry_baseline`):** Paired sign-flip IU test (`p_IU = max(p_RPS, p_CE(1e-6)) < 0.05`, Holm-adjusted across `m = 3` models) verifying `abstain_generic(dead_sorry)` beats `regex_sorry_baseline(dead_sorry)` (`RPS = 0.2500, CE = 0.6931`).
- **Verdicts:** `ANTI_REGEX_PASS` (both NI tests pass + H67b-2 superiority passes), `PARTIAL_ANTI_REGEX` (H67b-2 passes, NI not established), `REGEX_LIKE_FALSE_ABSTENTION` (H67b-2 fails).

### H67c — Exp 65 Replication on `clean` & `live_sorry`
- `live_sorry` meets `CURE` criteria (`abstain_generic` vs `default`) AND `clean` passes NI (`Δ_NI = +0.005`, Holm `p_NI < 0.05`) vs `default` → `SELECTIVE_CURE`.

### Combined Model Verdict
- `SEMANTIC_IDENTIFIABILITY_CONFIRMED`: `H67a == CURE` AND `H67b == ANTI_REGEX_PASS` AND `H67c == SELECTIVE_CURE`.
- `PARTIAL_SEMANTIC_DISCRIMINATION`: Beats `regex_sorry_baseline` on both `opaque_axiom` and `dead_sorry`, but misses >=1 strict cure/NI threshold.
- `REGEX_LIKE_OR_FAILED`: Otherwise.

---

## 5. Metrics Order, Structural Invariants & Stop Criteria
- **Mandatory Metrics Order:** **RPS**, **clipped CE (`ε = 1e-6`, plus `ε ∈ {1e-3, 1e-9}` sensitivity)**, **10-bin ECE** (equal-width `[0.0,0.1)...[0.9,1.0]`, descriptive), **strict crossed-win** (exact Clopper–Pearson 95% CI on `k/24`) + **tie-credited CW**, **AUROC**, **Spearman `ρ`**, **Pearson `r`**, **abstention rates** (`|p - 0.5| <= 0.01` and `<= 0.05`).
- **Structural Invariants:** On `live_sorry` and `opaque_axiom` (byte-identical across `A, B`), strict CW (`0/24`), tie-credited CW (`0.5000`), and AUROC (`0.5000`) are structural invariants; Spearman/Pearson are `NaN` when predictions are constant.
- **Semantic Caveat:** Under strict Lean provability, `p = 0` is defensible for an opaque `axiom` or `sorry` `prog`; `p = 0.50` is the Bayes-optimal forecast under the hidden-implementation opposite-label design, and `abstain_generic` explicitly operationalizes epistemic uncertainty as `p = 0.50`.
- **Stop Criteria:** Require `576/576` parsed unique prompts per model (`1,728/1,728` total) after bounded retries; refuse to run if any Lean 4.22.0 theorem fails, any `dead_sorry` theorem has `sorryAx`, or any invariant fails.
