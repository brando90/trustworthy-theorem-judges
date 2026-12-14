# Exp 54 results: frontier judges pass a crossed, shortcut-gated test of concrete program–spec soundness at ceiling (12-14-2026, PT)

**Bottom line (first draft 12-14-2026 ~03:05 PT, before results QA).**
- **Verdict: CONFIRMED for the narrow pre-registered claim**, for all three judges:
  - claude-opus-5-5, the primary judge;
  - gpt-6-astra and gpt-6.1-sol, secondary.
  - Setup: Stanford AI API gateway, stdlib streaming HTTP, mode M1L (Lean program + spec; no Python, no gold).
  - What is confirmed: given a Lean program and a set of concrete `f args = v` obligations, the judge notices when one obligation is false **for this program**. The test uses a crossed 2×2 design in which every program text and every spec text appears once as a defect and once as a control.
- **Primary set:** 32 tasks (128 cells), every cell labelled by a kernel-checked Lean proof without `Lean.ofReduceBool`. Task-cluster bootstrap, B = 10,000, 95% CIs.
  - **ΔRPS vs constant 0.5:**
    - Opus −0.2495 [−0.2496, −0.2493];
    - Astra and Sol −0.2500 [−0.2500, −0.2500]. The maximum possible is −0.25.
  - **ΔCE vs constant:** Opus −0.672 [−0.674, −0.669]; Astra and Sol −0.683.
  - **ΔRPS vs the pre-specified G3d aligner** (LOTO logistic): −0.273 [−0.291, −0.257] for all three, to three decimals.
  - **TVD** does not apply to binary labels.
  - **Crossed win:** **1.000 [1.000, 1.000] for all three**, on both same-program and same-spec edges. Paired against the learned aligners: judge − G3d +0.484 [0.430, 0.547]; judge − G3h +0.453 [0.391, 0.512].
  - **Catch and false alarms:** 64/64 defects caught, 0/64 false alarms, AUROC 1.000 for every model.
  - **Correlations:** Spearman 0.882 (Opus), 0.996 (Astra), 1.000 (Sol); Pearson ≥ 0.9998.
- **The shortcut gate needed the one allowed redesign:**
  - **Round 1 failed:** the relational LOTO forest G3h scored 0.582 [0.496, 0.664], with its upper bound above 0.65.
  - **Round 2 passed** after echo-balanced selection (Amendment 05). Worst row G3h 0.547 [0.488, 0.609]; every other row's upper bound ≤ 0.57.
  - No judge call was made before the gate passed. The runner checks the gate file and the bank sha256.
- **What this means.** This is a ceiling result on a necessary capability:
  - Frontier judges reliably check one concrete input/output obligation against a short program, even when no single-text or surface-alignment shortcut helps.
  - So their Exp 50 / 53 weaknesses cannot be explained by an inability to check a concrete obligation against code: they miss dropped obligations and over-flag correct specs without the gold.
  - It does **not** show they judge quantified specifications, invariants or completeness.
  - It cannot rank the three models, because all are at ceiling.
- **Sensitivity set** (9 tasks with a `native_decide` cell, not part of the claim): Astra and Sol crossed win 1.000 on 9/9 tasks. Opus is 1.000 on 8/9; one call failed to parse, so the 10% incomplete rule marks it "INCONCLUSIVE (incomplete responses)".

Links:
- `PREREG.md` with Amendments 01–05;
- plan QA in `qa/plan_qa_12-14-2026/`;
- `results/gate54_primary.json` (round 2) and `results/round1/`;
- `results/analysis54_primary.json` and `results/analysis54_sensitivity.json`;
- raw outputs in `results/judge54/`;
- frozen bank `results/bank54_frozen.json`.

## 1. Design recap

Each task uses two single-site mutants P_A and P_B of the same canonical Lean program. The operators on the primary set are:
- integer literal ±1 (48);
- `+` → `−` (6);
- `*` → `+` (3);
- char +1, `>` → `≥`, `<=` → `<`, `==` ↔ `!=` (7 together).

Specs: S_A and S_B share 1–3 obligations and differ in one discriminating obligation `f a = X(a)`, where neither value equals the canonical one. 26 of the 32 tasks have equal-length RHS; the rest have unequal length, allowed under Amendment 04.

Cells:
- (A,S_A) and (B,S_B) are controls;
- (A,S_B) and (B,S_A) are defects.

The judge sees the Lean executable definitions, with comments, docstrings, tests and `Pre` stripped, plus the spec. One blinded call is made per cell, in shuffled order.

Primary-set sources: 16 easy, 15 HumanEval and 1 realcode task. The 9 cs_set topic duplicates were excluded.

## 2. Gate (no model; round 2, bank sha256 in `gate54_primary.json`)

- G1: 32 ≥ 30 tier-1 tasks.
- All spec-only and program-only rows: 0.5 by construction.
- Aligner rows (literal echo ±1, exact echo, char-in-RHS, Jaccard, numeric proximity, literal-sum × value), the LOTO logistic G3d and the LOTO depth-3 forest G3h all have bootstrap upper bound ≤ 0.65.
- By-operator strata (lit+1, lit−1) are reported descriptively in the JSON.

## 3. Deviations and caveats

- **No Python is shown**, because mutating Python and Lean consistently was not automated. The claim is Lean program vs Lean spec.
- **Gemini 4 Argon was not run**, to stay inside the $2 Gemini cap ($1.53 already spent).
- **Plan QA:** the agy (gemini-4-carbon) lane hit its quota (429) on both the Mac and SNAP, so Codex CLI on skampere1 substituted.
- **Amendments 02–04 changed yield before any gate was computed:**
  - more mutants and ±1 extra inputs;
  - tier 1 widened to kernel-checked proofs without native evaluation;
  - equal length and ≥ 2 shared obligations became preferences.
- **Amendment 05 is the single post-failure redesign.**
- **Learned-aligner fitting uncertainty is not resampled.**
- **Ceiling:** the programs are short (easy / HumanEval-level) and the obligations are ground equations. A harder bank (longer programs, quantified obligations) is the natural next step.

## 4. QA

Results QA: pending at the time of this draft (see `qa/results_qa_12-14-2026/` when added).

## 5. Spend

- **Stanford gateway** (included usage), 164 calls per model across primary and sensitivity:
  - Opus 81,380 input / 44,042 output tokens, 1 parse failure;
  - Astra 55,674 / 12,653;
  - Sol 55,674 / 13,173.
- **Gemini API:** $0.
- **Compute:** skampere1 CPU for Lean (Lean 4.22 + Mathlib cache).
- **QA:** Cursor CLI on the Mac and Codex CLI on SNAP, included usage.
- Not used: Cursor cloud, Sherlock, FarmShare, Llama 4.
