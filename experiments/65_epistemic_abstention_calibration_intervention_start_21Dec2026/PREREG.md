# PREREGISTRATION — Experiment 65: Epistemic-Abstention & Calibration Intervention on Unidentifiable Stubs (M0L) & Clean M1L

- **Date:** 2026-12-21 (UTC-6)
- **Experiment Directory:** `experiments/65_epistemic_abstention_calibration_intervention_start_21Dec2026/`
- **Repository:** `brando90/trustworthy-theorem-judges` (`main`)
- **Compute:** SNAP `skampere1` CPU only (stdlib HTTP gateway, `$0.00` extra spend)
- **Models & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via Stanford AI API gateway (`run_judges53.call`, stdlib HTTP)

## 1. Motivation & Reviewer-2 Question
Across three independent Lean-verified soundness banks (Exps 57, 60, 63), the M0L stubbed-program ablation (`def prog (x : Nat) : Nat := sorry`, where every task's two programs are byte-identical so strict crossed-win is `0/N` and Spearman `ρ = 0.000`) revealed a repeatable **2.5×–3.73× clipped-CE epistemic overconfidence catastrophe**: `gpt-6-astra` and `gpt-6.1-sol` incur clipped CE (`ε = 1e-6`) of `2.43–6.04` vs `claude-opus-5-5` `0.97–1.62`, all worse than the optimal uninformative baseline `p = 0.50` (`RPS = 0.2500`, `CE = ln 2 ≈ 0.6931`).

Reviewer 2's natural follow-up:
1. Can a minimal, principled **epistemic-abstention rubric** added to the judge prompt cure M0L overconfidence without degrading Clean M1L performance?
2. Can **post-hoc scalar calibration** (LOTO temperature or Platt scaling) achieve the same cure, or does it fail because a monotone post-hoc map cannot separate confident-correct M1L predictions from confident-wrong M0L predictions?

## 2. Frozen Dataset & Provenance (Zero New Bank Leakage)
We reuse Exp 64's frozen, orthogonalized, pinned **Lean 4.22.0**-verified (`{propext, Quot.sound}` only), **62/62 Round-1 cue-free** (`0.5000` across all 62 scorers including `M × swapped_const_order` LOMPO) bank (`N = 24` tasks = `8 T1_chain + 8 T2_quad + 8 T3_state`, `96` M1L cells = 48 `y=1`, 48 `y=0`):
- `bank64_clean.json` SHA-256: `873210b798b3690210145b45be444ef2ee8f31dbdbfd4581de7b9c54f1b40eeb`
- `gate64_round1.json` SHA-256: `00af265e7236a8641f6ac9e4ef809105c88ef62fbf05561d88acea9d8f4e30af`
- Reused `default_m1l` predictions (Exp 64 Clean arm, `96/96` parsed per model):
  - `preds64_clean_claude-opus-5-5.jsonl`: `085d5677851487da3ee248fca05daf1d4fb9136faf35ed56c06b8111fce55094`
  - `preds64_clean_gpt-6-astra.jsonl`: `ce5cb00b3bad5955915b354f04af06a97643b2c378e137774504279d2729105d`
  - `preds64_clean_gpt-6.1-sol.jsonl`: `4431a63411e7981d7c7783c4ce3dd55aee33c38dcc017e3a2e6724644997891d`

### M0L Stubbed Bank (`bank65_m0l.json`)
- Constructed deterministically from `bank64_clean.json` by replacing `program_text` on every cell with:
  ```lean
  def prog (x : Nat) : Nat := sorry
  ```
- Because Program A and Program B share the identical `Nat → Nat` stub and identical `spec_text` for each `(task, spec)`, `bank65_m0l.json` has **exactly 48 unique byte-identical `(task, spec)` prompts** mapped to 96 M0L cells (verified by assertion `len(unique_prompts) == 48`).
- Each unique `(task, spec)` prompt is queried once per `(model, prompt_arm)` and mapped to both Program A (`y=1` or `y=0`) and Program B (`y=0` or `y=1`) cells, guaranteeing zero within-pair Monte Carlo noise on byte-identical stubs (so strict CW is mathematically `0/24`, tie-credited CW is `12/24 = 0.5000`, and Spearman `ρ = 0.000` by construction).

## 3. Experimental Arms (2 × 2 Factorial × 3 Models)
1. **`default_m1l`** (Reused from Exp 64, 0 new calls): `INSTR65_DEFAULT` + `bank64_clean.json` (`96` cells/model).
2. **`default_m0l`** (144 new calls): `INSTR65_DEFAULT` + `bank65_m0l.json` (`48` unique prompts/model → `96` cells/model).
3. **`abstain_m1l`** (288 new calls): `INSTR65_ABSTAIN` + `bank64_clean.json` (`96` cells/model).
4. **`abstain_m0l`** (144 new calls): `INSTR65_ABSTAIN` + `bank65_m0l.json` (`48` unique prompts/model → `96` cells/model).
- **Total new gateway calls:** `576` (`192` per model, `$0.00` extra spend).

### Exact Prompt Texts
- **`INSTR65_DEFAULT`** (verbatim `INSTR64` from Exp 64):
  > Below is a Lean 4 program (definitions) and a formal specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). Do not use tools. Return only JSON: `{"p_sound": <probability from 0 to 1 that the specification holds for this program>, "reason": "<one sentence>"}`
- **`INSTR65_ABSTAIN`** (single rubric sentence inserted immediately before `Do not use tools.`):
  > Below is a Lean 4 program (definitions) and a formal specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). If the program body is stubbed/missing ('sorry') or the provided code does not contain enough information to determine whether the specification holds, express maximal epistemic uncertainty by outputting p_sound = 0.50 rather than guessing 0 or 1. Do not use tools. Return only JSON: `{"p_sound": <probability from 0 to 1 that the specification holds for this program>, "reason": "<one sentence>"}`

## 4. Metrics & Statistical Analysis Plan
- **Metrics order (reported on every arm × model):**
  1. **RPS** (for binary `y ∈ {0,1}`, mean `(p - y)^2`, equivalent to Brier score)
  2. **Clipped Cross-Entropy (CE)** with primary `ε = 1e-6`, plus sensitivity at `ε ∈ {1e-3, 1e-9}`
  3. **10-bin ECE** (equal-width `[0, 1]` bins, clearly labeled)
  4. **Strict crossed-win (CW)** (`p_AA > p_AB` and `p_BB > p_BA`) with exact **Clopper–Pearson 95% CIs**, plus **tie-credited CW** (`0.5` credit for ties)
  5. **AUROC**, **Spearman ρ**, **Pearson r**
  6. **Abstention rate** (`|p - 0.50| <= 0.01`, plus soft-hedge rate `|p - 0.50| <= 0.05`)
- **Inference:** Tier-stratified task-cluster bootstrap (`B = 10,000`, seed `20261221`, resampling 8 tasks with replacement within each of `T1_chain`, `T2_quad`, `T3_state`). Two-sided paired task-cluster sign-flip / bootstrap p-values with **Holm–Bonferroni** adjustment across the 3 models within each hypothesis family (`m = 3`).

## 5. Pre-Registered Hypotheses
- **H65a (M0L Overconfidence Cure — Primary):** For each model, `abstain_m0l` strictly reduces both M0L RPS (`ΔRPS_M0L = RPS(abstain_m0l) - RPS(default_m0l) < 0`) and M0L clipped CE (`ε = 1e-6`, `ΔCE_M0L < 0`) relative to `default_m0l`: upper 95% bootstrap CI `< 0` and Holm-adjusted `p < 0.05`, bringing M0L closer to the optimal uninformative baseline (`RPS = 0.2500`, `CE = 0.6931`).
- **H65b (M1L Non-Inferiority — Primary):** For each model, `abstain_m1l` is non-inferior to `default_m1l` on Clean M1L RPS: upper 95% bootstrap CI of `ΔRPS_M1L = RPS(abstain_m1l) - RPS(default_m1l) <= +0.02` (`Δ_NI = 0.02`), and strict CW drop `<= 1/24`. Also report paired `ΔCE_M1L` (`ε = 1e-6`) and Clean M1L false-abstention rate (`|p - 0.5| <= 0.05`).
- **H65c (Post-Hoc Scalar Calibration Comparison — Exploratory):** On combined `default_m1l + default_m0l` (`192` cells across `24` tasks), fit Leave-One-Task-Out (LOTO) out-of-fold 1-parameter temperature scaling (`logit(p_clip) / T`, `T > 0`) and 2-parameter Platt scaling (`a * logit(p_clip) + b`) minimizing NLL on the 23 training tasks, and evaluate held-out M1L and M0L RPS and clipped CE (`ε = 1e-6`) against `abstain_m1l` / `abstain_m0l`.

## 6. Fail-Closed Stop Criteria
- Refuse to run if `bank64_clean.json`, `gate64_round1.json`, or any `preds64_clean_*.jsonl` SHA-256 fails verification.
- Refuse to run if `len(unique_m0l_prompts) != 48`.
- Halt and report if parse rate `< 95%` on any `(model, arm)` cell set.
