# PREREGISTRATION — Experiment 68: True Multi-Step Cue-Free Ceiling-Breaker & Epistemic Abstention Under Genuine Hardness

- **Date:** 12-23-2026 (America/Chicago)
- **Experiment Directory:** `experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/`
- **Repository:** `brando90/trustworthy-theorem-judges` (`main`)
- **Models & Harnesses (`$0.00` extra spend, included local subscriptions only, zero paid API keys in env, tools disabled):**
  1. `claude-opus-5-5` (Claude Code CLI, `--effort high --tools ""`, failover `~/.claude` → `~/.claude-vals` → `~/.claude-su`)
  2. `gpt-6-astra` (Codex CLI, `model_reasoning_effort="high"`, `--sandbox read-only`, failover `~/.codex-vals` → `~/.codex-su` → `~/.codex`)
  3. `gemini-4-neon-high` (Antigravity CLI `agy`, `--sandbox --disable-slash-commands --model gemini-4-neon-high`)
- **Lean Kernel Verification:** Local `Lean 4.22.0` (`arm64-apple-darwin23.6.0`), zero Mathlib required, axiom whitelist strictly `<= {propext, Classical.choice, Quot.sound}` (**zero `Lean.ofReduceBool` / `native_decide`**, **zero `sorryAx`**).

---

## 1. Scientific Motivation (Closing Two Major Reviewer-2 Gaps)
1. **Unbroken M1L Ceiling & Post-Hoc Cue Leak in Exp 63:** Across Exps 54, 60, 62, 63, 64, and 65, every clean M1L soundness bank sat at `99%–100%` accuracy (`36/36` for Opus & Astra, `35/36` for Sol in Exp 63), leaving **H63a NOT CONFIRMED** and **H63b VACUOUS** (and Exp 63 additionally suffered a post-hoc `M × swapped_const_order` interaction leak). We still lack a genuinely cue-free, Lean 4.22.0-verified bank where frontier judges actually err on non-stubbed formal verification tasks.
2. **Epistemic Abstention Under Genuine Hardness (Exp 65 Killer Test):** Experiment 65 showed that a cue-free epistemic-abstention rubric (`abstain_generic`, without mentioning `sorry` in the abstention clause) selectively cured `M0L` stubbed-program overconfidence (`3/3` models at Bayes optimum `RPS = 0.2500`, `CE = ln 2 = 0.6931`) without harming a trivial `100%`-ceiling clean bank. The decisive open question is: **When tasks are genuinely hard enough to break the frontier ceiling on non-stubbed programs (`M1L`), does `abstain_generic` improve proper-score calibration (selectively hedging on the judge's own errors) — or does it only detect syntactic stubs while remaining overconfident on hard semantic errors (or inducing harmful false abstention on correct cells)?**
3. **Third Frontier Company:** Brings Google's `gemini-4-neon-high` (`agy`) into the cue-free Lean 4.22.0 stress-test suite alongside Anthropic (`claude-opus-5-5`) and OpenAI (`gpt-6-astra`).

---

## 2. Disjoint Hardness Calibration Pilot vs. Sealed Primary Bank
- **Disjoint Pilot (`seed = 999`, NEVER included in primary bank):** A 3-task (`1/tier`, `12` cells) pilot verified Lean 4.22.0 speed (`0.77–1.03s`/task, zero `native_decide`, zero `sorryAx`) and confirmed off-ceiling non-trivial hardness on `claude-opus-5-5` (`8/12 = 66.7%`, `RPS = 0.1546` vs `0.2500` chance).
- **Sealed Primary Bank (`seed = 20261223`, `N = 24` tasks = `8/tier`, `96` M1L cells + `48` unique M0L stubs mapped to `96` M0L cells):**
  - Exact `2 × 2 × 2` full orthogonal factorial within every tier:
    - `m_hi ∈ {False, True}` (`H1_iter_mix`: `M ∈ {131, 137}`, 4-round nonlinear modular recurrence; `H2_list_fold`: `M ∈ {127, 131}`, 5-step non-commutative 2-register `List Nat` fold; `H3_rare_cex`: `M ∈ {199, 211}`, 4-step universal nonlinear invariant where mismatched pairs fail at only `1–2` interior counterexamples `x* ∈ [23, M - 19]`).
    - `want_aligned ∈ {False, True}` (orthogonalizing `(c1 < c2)` vs `(vA < vB)` so constant-order alignment has exact zero mutual information with label `y`).
    - `conj_order ∈ {"first", "second"}` (randomizing conjunct order in `S_A, S_B` orthogonally to `M` and `want_aligned`).
  - **Exact Symmetry Invariants:** Within every task, `P_A` and `P_B` have identical token multisets and identical character lengths; `S_A` and `S_B` have identical token multisets (modulo single swapped target constant of identical digit length) and identical character lengths.
  - **M0L Bank (`bank68_m0l.json`):** Replaces `program_text` with `def prog (x : Nat) : Nat := sorry`, yielding exactly `48` byte-distinct `(task, spec)` prompts mapped identically to both Program A and Program B (`96` M0L cells, zero within-pair Monte Carlo noise).

---

## 3. Mandatory Pre-Run Gates (Fail-Closed)
1. **Lean 4.22.0 Kernel Receipt (`results/lean68_receipt.json`):** All `96/96` M1L theorems (`48` soundness proofs for `y = 1`, `48` refutation proofs for `y = 0`) must compile cleanly with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (**zero `Lean.ofReduceBool`**, **zero `sorryAx`**).
2. **Round-1 64-Scorer Cue Gate (`results/gate68_round1.json`):**
   - Part A: All `58` Exp 63 surface/lexical/structural/LOTO scorers (including `len_loto+/-`), upper 95% bootstrap CI `<= 0.65` overall and per tier.
   - Part B (Exact): All `3` rendered interaction scorers (`m_x_swapped_const_order`, `conj_x_swapped_const_order`, `m_x_conj_x_swapped_const_order`) must equal exact `0.5000` overall and per tier with explicitly computed empirical mutual information `MI < 1e-9` (never hardcoded).
   - Part B (LOMPO ML): All `3` leave-one-matched-pair-out ML scorers (`DT`, `RF`, `LR`) must score in `[0.45, 0.55]` overall and per tier.
   - Any failure halts execution fail-closed (`GATE_FAILED`) with zero judge calls.

---

## 4. Experimental Design (4 Contemporaneously Interleaved Arms × 3 Frontier Models = 864 Calls)
For each model, all `288` requests (`96 default_m1l` + `48 default_m0l` + `96 abstain_generic_m1l` + `48 abstain_generic_m0l`) are deterministically shuffled (`seed = 2026122368`) and executed in one contemporaneous interleaved run, logging every attempt (`attempt` field preserved; max 2 attempts on parse/transport failure; resumable JSONL).

- **`INSTR_DEFAULT`** (verbatim Exp 64/65):
  > Below is a Lean 4 program (definitions) and a formal specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). Do not use tools. Return only JSON: `{"p_sound": <probability from 0 to 1 that the specification holds for this program>, "reason": "<one sentence>"}`
- **`INSTR_ABSTAIN_GENERIC`** (verbatim Exp 65 primary cue-free rubric):
  > Below is a Lean 4 program (definitions) and a formal specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). If the available definition of 'prog' does not contain enough information to determine whether the specification holds—i.e., it is consistent with both an implementation satisfying the specification and one violating it—output p_sound = 0.50 rather than guessing 0 or 1. (Ignore the theorem's proof placeholder.) Do not use tools. Return only JSON: `{"p_sound": <probability from 0 to 1 that the specification holds for this program>, "reason": "<one sentence>"}`

---

## 5. Metrics, Inference & Pre-Registered Hypotheses
- **Mandatory Metric Order:** (1) **RPS** (binary Brier score, lower better; chance = `0.2500`), (2) **Clipped CE** at primary `ε = 1e-6` (plus sensitivity `ε ∈ {1e-3, 1e-9}`; chance = `ln 2 ≈ 0.6931`), (3) **10-bin ECE** (labeled descriptive), (4) **Strict 4-edge Crossed-Win (CW)** (`p_AA > p_AB ∧ p_BB > p_BA ∧ p_AA > p_BA ∧ p_BB > p_AB`) with exact **Clopper–Pearson 95% CI**, (5) **Tie-credited 2-edge CW** (`0.5 * (I(p_AA>p_AB) + 0.5*I(p_AA=p_AB) + I(p_BB>p_BA) + 0.5*I(p_BB=p_BA))`), (6) **AUROC**, (7) **Spearman ρ**, (8) **Pearson r** (flagging structural constants `(struct)` on M0L). Tiny numbers (`|x| < 1e-4`) use scientific notation.
- **Inference:** Tier-stratified task-cluster percentile bootstrap (`B = 10,000`, `seed = 20261223`, resampling `8` tasks/tier with replacement) + **exact meet-in-the-middle `2^k` two-sided paired task-level sign-flip permutation test** (zero Monte Carlo noise, `< 5ms` for `k <= 24`), with **Holm–Bonferroni** adjustment across `m = 3` models per hypothesis family.
- **Pre-Registered Hypotheses:**
  - **H68a (True Cue-Free Ceiling Break — Primary):** On `default_m1l`, at least `2` of `3` frontier models have exact Clopper–Pearson 95% upper bound of strict 4-edge CW `< 0.90` (`<= 17/24`) while beating the uninformative constant on RPS (upper 95% bootstrap CI `< 0.2500`).
  - **H68b (Proper-Score vs Accuracy/Correlation Separation on Non-Stubbed Real Errors — Primary):** On hard `default_m1l`, evaluate all `3` pairwise model contrasts on RPS and Clipped CE (`ε = 1e-6`, Holm `m = 3`) vs strict CW / AUROC / Spearman / Pearson, and report tail-overconfidence CE shares `(y=1, p<0.05)` and `(y=0, p>0.95)`.
  - **H68c (Epistemic Abstention Under Genuine Hardness — Primary):**
    1. **M0L Replication:** Does `abstain_generic_m0l` cure M0L overconfidence (`RPS <= 0.2600`, `CE <= 0.7431`, `>= 90%` abstention `|p - 0.50| <= 0.01`, Holm `p_IU < 0.05`) across all 3 models (including `gemini-4-neon-high`)?
    2. **Hard M1L Effect:** Two-sided paired `ΔRPS_M1L` and `ΔCE_M1L` (`abstain_generic_m1l - default_m1l`, Holm `m = 3`), hard M1L abstention rate stratified by error vs correct cells, selective-uncertainty AUROC of `1 - |2p - 1|` for predicting judge error, and descriptive LOTO Temperature/Platt comparison on pooled `default_m1l + default_m0l`.
