# Exp 54 results: frontier judges pass a crossed, shortcut-gated test of concrete program–spec soundness at ceiling (12-14-2026, PT)

**Bottom line (12-14-2026 ~03:30 PT; revised after results QA by agy gemini-4-carbon-high and Cursor grok-4.7-high, both ACCEPT-WITH-FIXES; consensus fixes applied, see §4).**
- **Verdict: CONFIRMED for the narrow pre-registered claim**, for all three judges:
  - claude-opus-5-5, the primary judge;
  - gpt-6-astra and gpt-6.1-sol, secondary.
  - Setup: Stanford AI API gateway, stdlib streaming HTTP, mode M1L (Lean program + spec; no Python, no gold).
  - What is confirmed: given a Lean program and a set of concrete `f args = v` obligations, the judge notices when one obligation is false **for this program**. The test uses a crossed 2×2 design in which every program text and every spec text appears once as a defect and once as a control.
- **Primary set:** 32 tasks (128 cells), every cell labelled by a kernel-checked Lean proof without `Lean.ofReduceBool`. Task-cluster bootstrap, B = 10,000, 95% CIs.
  - **ΔRPS vs constant 0.5:**
    - Opus −0.2495 [−0.2496, −0.2493];
    - Astra and Sol −0.2500 [−0.2500, −0.2500]. −0.25 is the floor (best possible) of ΔRPS vs 0.5; RPS here is the binary Brier score.
  - **ΔCE vs constant:** Opus −0.672 [−0.674, −0.669]; Astra and Sol −0.683 [−0.683, −0.683]. CE uses probabilities clipped to [0.01, 0.99], so the floor is ln(0.5/0.99) = −0.683, not −ln 2.
  - **ΔRPS vs the pre-specified G3d aligner** (LOTO logistic): Opus −0.273 [−0.291, −0.258]; Astra and Sol −0.273 [−0.292, −0.258].
  - **ΔCE vs G3d:** Opus −0.757 [−0.832, −0.697]; Astra and Sol −0.769 [−0.843, −0.710].
  - **TVD** (mean |p − y| on binary labels; not a proper score): Opus 0.021, Astra 0.000, Sol 0.000.
  - **Crossed win:** **1.000 [1.000, 1.000] for all three**, on both same-program and same-spec edges. Paired against the learned aligners: judge − G3d +0.484 [0.430, 0.547]; judge − G3h +0.453 [0.391, 0.512].
  - **Catch and false alarms:** 64/64 defects caught, 0/64 false alarms, AUROC 1.000 for every model.
  - **Correlations:** Spearman 0.882 (Opus), 0.996 (Astra), 1.000 (Sol); Pearson ≥ 0.9998. Opus's lower Spearman reflects untied continuous probabilities against binary labels (≈0.866 is the cap for a tie-free perfect ranker on balanced labels), not ranking errors.
- **The shortcut gate needed the one allowed redesign:**
  - **Round 1 failed:** the relational LOTO forest G3h scored 0.582 [0.496, 0.664], with its upper bound above 0.65.
  - **Round 2 passed** after echo-balanced selection (Amendment 05). Worst row G3h 0.547 [0.488, 0.609]; every other row's upper bound ≤ 0.571 (G3d logistic 0.5703).
  - No judge call was made before the gate passed. The runner checks the gate file and the bank sha256.
  - Caveat (QA): the Amendment 05 selection criterion was chosen after seeing round 1 and was applied to the same task pool, so round 2's gate is an in-sample, post-selection bound. Both rounds are reported; the judge margin over G3h (+0.45) is far larger than the round-1/round-2 gate difference (0.035).
- **Equal-length subset** (Amendment 04 sensitivity, 26 tasks): every model flags 52/52 defects and 0/52 controls, so crossed win is 1.000 there too.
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
- integer literal ±1 (48 of the 64 mutant programs; 2 programs per task);
- `+` → `−` (6);
- `*` → `+` (3);
- char +1, `>` → `≥`, `<=` → `<`, `==` ↔ `!=` (7 together).

(The `by_operator` strata in the JSON index each task by one mutant only, so they count tasks, not programs; per-operator claims are not made.)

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
- The PREREG's G2 token-bag LOTO logistic row is not a separate row in `gate54_primary.json`; G3d (logistic on literal/relational features) and the single-text length/literal-sum rows cover it only partly. Recorded as a deviation.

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
- **Labels:** each obligation (or its negation, for the discriminating one) is proved as a named theorem; a label counts only if Lean exits 0 with no `sorry`/`error` in the output and, for tier 1, `#print axioms` lacks `Lean.ofReduceBool`.
- **Gateway reasoning settings** were the gateway defaults and were not logged per call (Opus averaged ≈269 output tokens per call, so some reasoning was likely used).
- **Ceiling:** the programs are short (easy / HumanEval-level) and the obligations are ground equations. A harder bank (longer programs, quantified obligations) is the natural next step.

## 4. QA

Results QA (12-14-2026 ~03:08–03:30 PT), prompt in Brando's voice with results.md, Amendments 01–05, gate/analysis JSON and all 4 prompts of one random task:
- **agy (gemini-4-carbon, high): ACCEPT-WITH-FIXES** (`qa/results_qa_12-14-2026/review_agy_gemini-4-carbon-high.md`). CONFIRMED holds for the narrow ground-equation claim; no leakage found in the sample quad (Opus overrides a misleading function name). Must-fixes: misrounded ΔRPS-vs-G3d bounds, G3d 0.5703 vs "≤ 0.57", "maximum" → floor, CE clipping, TVD, Spearman tie ceiling, add the 26-task equal-length readout and ΔCE vs G3d, flag the round-2 gate as post-selection, note G2 and by-operator counting, log reasoning settings. **All applied above.**
- **Cursor CLI (grok-4.7-high): ACCEPT-WITH-FIXES** (`qa/results_qa_12-14-2026/review_cursor_grok-4.7-high.md`). It finished at 03:20 PT but was only retrieved at 06:00 PT. It reviewed the first draft (0183530) and confirmed the numbers against the JSON and logs. CONFIRMED holds for Opus on the echo-balanced bank.

**Consensus (both reviewers) and what was done:**
- Separate ΔRPS-vs-G3d intervals per model, and "≤ 0.57" replaced by G3d 0.5703: applied.
- Add the 26-task equal-length readout: applied.
- Report both gate rounds and call round 2 post-selection / one adaptive re-selection: applied.
- Keep the claim narrow, next to Exp 50/53: applied here and in the paper.

**Cursor-only points, recorded but not applied** (not raised by agy, and they do not change the verdict):
- The [1.000, 1.000] crossed-win interval is a bootstrap of a constant; the two-sided 95% Clopper–Pearson lower bound for 32/32 tasks is 0.891.
- The paired win gaps equal 1 minus the aligner's win.
- Opus is the pre-registered confirmatory judge; Astra and Sol are secondary.
- Drop "cue-free" from the folder/PREREG title (Amendment 01 dropped the word). The title is left unchanged to keep the committed history stable.

## 5. Spend

- **Stanford gateway** (included usage), 164 calls per model across primary and sensitivity:
  - Opus 81,380 input / 44,042 output tokens, 1 parse failure;
  - Astra 55,674 / 12,653;
  - Sol 55,674 / 13,173.
- **Gemini API:** $0.
- **Compute:** skampere1 CPU for Lean (Lean 4.22 + Mathlib cache).
- **QA:** plan QA Cursor CLI (Mac) + Codex CLI (SNAP, substitute for agy); results QA agy on the Mac; all included usage.
- Not used: Cursor cloud, Sherlock, FarmShare, Llama 4.
