# Exp 54 PREREG: cue-free crossed 2×2 (program × spec) test of program–spec soundness judgment

Written 12-14-2026 01:00 PT, **before** the bank is built and before any judge call. Owner: Trustworthy AI Judges For VB (AGI) Grok Bot (claimed in agent-sync, `assistants/experiment-claims.md`).

## Why

Exp 51, Exp 50 Amendment 02 and Exp 53 used single-site defect families (W/O/D) paired with an edited control. Program-free parsers solve them within task (Exp 53 frozen bank: W 1.000, O 1.000, D 0.983). So matched-pair "detection" there cannot show that a judge checks a spec **against its program**. Both Exp 53 plan reviewers named the crossed design as the next step (`../53_*/DESIGN_V2.md`), with these must-fixes:
1. the spec edit must not echo the program edit (no shared mutated token), with an aligner gate ≤ 0.65;
2. no task-revealing docstrings or tests in what the judge sees;
3. use all four within-task edges, one blinded call per cell;
4. every control proved in the kernel;
5. soundness only, completeness descriptive.

## Claim tested (narrow)

**Program–spec soundness on concrete obligations:** given a Lean program and a Lean specification, does the judge notice when the specification states something false about *this* program? Completeness is not tested.

## Design

For each task (Exp 53 source list, easy/humaneval/realcode; 9 tasks that are topic duplicates of cs_set excluded up front; see `scripts/gen54.py` `EXCLUDE`):
- **Programs.** P_A and P_B are two **single-site mutants of the same canonical program** C. Operators: integer literal ±1, comparison flips (< ↔ ≤, > ↔ ≥), && ↔ ||, + ↔ −, * → +, == ↔ !=, char literal +1. Neither program is the original, so "which one looks right" carries no signal. Same-site pairs (e.g. k+1 vs k−1) are preferred, otherwise different sites. The program shown is the Lean executable definitions only, with comments, docstrings, `#eval`s and examples stripped. No Python is shown, because the Python cannot be mutated consistently; this is a deviation from the Exp 50 M1 mode.
- **Specs.** S_X = gold `Pre` (if any) plus 3–4 obligations `theorem obligation_k : f args = v := by sorry` on gold example inputs:
  - ≥ 2 shared obligations where A and B agree, so they are identical in S_A and S_B;
  - one discriminating obligation at input a, where A(a) ≠ B(a);
  - neither A(a) nor B(a) equals the canonical C(a), so neither spec states the "natural" value;
  - repr(A(a)) and repr(B(a)) have equal length;
  - same order and same position in S_A and S_B. S_A and S_B differ only in the one value token, and that value is computed, not copied from the program edit.
- **Cells:** (P_A,S_A) and (P_B,S_B) are controls; (P_A,S_B) and (P_B,S_A) are defects. **Every program text and every spec text appears once as a defect and once as a control**, so any feature of the program alone or of the spec alone has crossed win exactly 0.5 by construction.
- **Labels (Lean, CPU, skampere1, Lean 4.22 + Mathlib cache):**
  - a control needs every obligation proved on its program;
  - a defect needs the negation of the discriminating obligation proved on its program, plus the shared obligations proved;
  - tactics are tried in order: tier 1 = kernel `decide` or `rfl`; tier 2 = `native_decide`.
  - **Primary set** = tasks whose four cells are all verified at tier 1. Tasks with any tier-2 cell are a sensitivity set.

## Cue gate (must pass on the frozen, verified primary set BEFORE any judge call)

The crossed win of a scorer s on a task is the **unweighted mean of the four within-task edges**: same program A (s(A,S_B) > s(A,S_A)), same program B, same spec S_A (s(B,S_A) > s(A,S_A)), and same spec S_B; ties count ½. It is aggregated as the task-weighted mean.

| ID | baseline (no model) | pass rule |
|---|---|---|
| G1 | primary tasks with all 4 cells tier-1 verified | ≥ 30 |
| G2 | spec-only and program-only scorers: length, token count, value magnitude, mutation operator, LOTO token-bag logistic | crossed win ∈ [0.35, 0.65] (0.5 expected by construction; checks the code) |
| G3a | aligner, literal overlap: number of spec literal tokens (numbers, chars, strings) present in the program, with ±1 and < / ≤ normalisation | ∈ [0.35, 0.65] |
| G3b | aligner, token Jaccard between spec and program | ∈ [0.35, 0.65] |
| G3c | aligner, numeric proximity: min \|v − k\| between the discriminating value and any program integer literal | ∈ [0.35, 0.65] |
| G3d | aligner, LOTO logistic regression on G3a–c plus their products with spec/program features | ∈ [0.35, 0.65] |
| G3e | aligner, mutation-direction: sign(program literal sum − task-free reference 0) × sign(discriminating value) | ∈ [0.35, 0.65] |

- **If any gate row fails:** one redesign is allowed (selection rules only, e.g. drop the offending operator class or require different-site pairs). The redesign is recorded as an amendment, re-frozen and re-gated.
- **If it fails again: STOP.** No judge call; the gate failure is the finding.

## Judges and harness

- Mode **M1L**: Lean program + spec, no gold, no Python. One call per cell. Cell order is shuffled (seed 20261214) and each call is independent, so the judge never sees two cells of one task together.
- **Primary:** `claude-opus-5-5` via the Stanford AI API gateway (stdlib streaming HTTP, included usage).
- **Secondary:** `gpt-6-astra` and `gpt-6.1-sol` via the same gateway.
- **No Gemini API** (Argon) unless total Gemini spend stays ≤ $2; $1.53 has already been spent, and 4N Argon calls would exceed it, so Argon is not run.
- Fallback if a gateway model is blocked: Claude Code / Codex CLI / agy / open-weight on SNAP. The substitution is logged and that model becomes secondary.
- Prompt: `scripts/run_judges54.py` `INSTR54` (frozen with this PREREG). Output JSON `{"p_defective": p, "reason": ...}`. ≤ 2 parse attempts and ≤ 4 transport retries.

## Analysis (frozen in `scripts/analyze54.py` before any call)

Reported in this order:
1. **ΔRPS** (binary RPS = Brier) and **ΔCE** (clip [0.01, 0.99]) vs the constant 0.5 (the leave-one-task-out base rate is exactly 0.5 by design), and vs the G3d aligner's LOTO probabilities. TVD does not apply to binary labels.
2. **Crossed win** (primary metric), by edge type (same-program / same-spec), and the paired (judge − best aligner) crossed win.
3. AUROC; Spearman and Pearson (point-biserial) of p with the label.

- **Bootstrap:** paired task-cluster, B = 10,000, seed 20261214, 95% percentile intervals.

### Decision rule (primary model claude-opus-5-5, primary set)

- **CONFIRMED:** crossed win CI lower bound > 0.5, **and** paired (judge − best gate aligner) crossed win CI lower bound > 0, **and** ΔRPS vs constant CI upper bound < 0.
- **REFUTED:** crossed win CI upper bound ≤ 0.60, i.e. at most a weak agreement check.
- **INCONCLUSIVE:** otherwise.

Secondary models get the same labels, descriptively. Nothing here tests completeness or a gold-free deployment setting with Python.

## Rules

- SNAP CPU only (skampere1/2/3), else Brando's Mac; no Sherlock, FarmShare, Cursor cloud or Llama 4.
- Keys are read at runtime and never written.
- Commit to main under this folder.
- Plan QA: Cursor CLI `grok-4.7-high` + agy `gemini-4-carbon` high. Go with the consensus.

---

## AMENDMENT 01 (12-14-2026 01:45 PT): plan-QA fixes, before the bank is frozen and before any judge call

**Plan QA** (prompt and reviews in `qa/plan_qa_12-14-2026/`):
- Cursor CLI `grok-4.7-high`: GO-WITH-FIXES.
- agy `gemini-4-carbon` high: **not run**. agy returned "Individual quota reached" (429) on both the Mac and skampere1, with a reset about 2 h later.
- **Substitute second reviewer:** Codex CLI (`codex exec -s read-only`, Brando's account, default model) on skampere1: GO-WITH-FIXES.

**Consensus: GO-WITH-FIXES.** Both reviewers agree on the following, and all of it is applied:
1. **Name and claim.** Drop "cue-free". The claim is *program-conditioned validity of finite concrete Lean input/output obligations, under a crossed design that balances each program and spec text and controls for preregistered shallow baselines*. It is a necessary capability for a soundness judge, not evidence of general specification verification. It says nothing about quantifiers, invariants or completeness.
2. **The gate uses judge-visible text only.**
   - Hidden mutation metadata is used only to stratify the report by operator, never as a feature.
   - Added rows:
     - exact RHS-token echo (no ±1);
     - program char or string literal contained in the RHS;
     - visible literal-sum × value;
     - value digit, parity and length;
     - residual of the value against the shared obligations' values;
     - a leave-one-task-out (LOTO) shallow random forest (depth 3) over position-sensitive program literals × output value and last digit (Codex's relational shortcut). This is G3h.
   - A row **fails if its bootstrap 95% upper bound exceeds 0.65**. Both signs of each scorer are tested, plus the inverse of the learned aligners.
   - The gate is reported per mutation operator for strata with ≥ 5 tasks. This is descriptive.
3. **Learned aligners.** Standardisation is fitted inside each LOTO fold. The comparators are pre-specified, G3d (logistic) and G3h (forest), instead of the best of many. Their fitting uncertainty is not resampled, and the paper says so.
4. **Disjoint decision rule** (primary model, primary set, unrounded values):
   - **CONFIRMED:** crossed-win lower bound > 0.60, **and** paired (judge − G3d) lower bound > 0, **and** paired (judge − G3h) lower bound > 0, **and** the ΔRPS upper bound < 0 against both the constant 0.5 and G3d.
   - **REFUTED:** crossed-win upper bound ≤ 0.60.
   - **INCONCLUSIVE:** otherwise.
   - The population is the primary tasks with all 4 cells answered. If more than 10% of tasks are incomplete, the result is INCONCLUSIVE.
5. **Labels.**
   - `def Pre` is removed from the judge-visible spec, so every obligation shown is unconditional and proved.
   - A cell is rejected unless every `theorem obligation_k` line is extracted, in order, with a valid discriminating index.
   - The RHS is rendered at full width (`Std.Format.pretty … 1000000`), so a wrapped multi-line `repr` cannot be truncated. Kernel `decide` / `rfl` on the shown statement is the round-trip check.
   - The checker must reject a planted false goal and accept a planted true one before labelling.
   - `native_decide` stays in the sensitivity set only.
   - `EXCLUDE` is also enforced in `build`.
6. **The runner enforces the gate.** `run_judges54.py` exits unless `results/gate54_primary.json` has `gate_pass: true` **and** its recorded `bank_sha256` equals the frozen bank's. Resume skips a cell only when both its id and its prompt sha256 match.

**Known residual (Codex):** an arbitrary task-specific two-text association, such as "the multiplication factor is 3 iff the output ends in 2", can identify cells within one task. A judge can exploit such an association only through a cross-task regularity, which the LOTO learned aligners test, or by evaluating the program, which is the skill being tested. We state this limitation.

---

## AMENDMENT 02 (12-14-2026 01:55 PT): pre-freeze yield change; no bank frozen, no gate computed, no judge call

- **What happened.** The first build (MAXMUT = 14, gold example inputs only) produced only **28 tasks** with a valid crossed quad: 87 tasks with a working canonical program, of which 59 had no admissible pair. That is below G1 (≥ 30). No bank was frozen, no label run, and no gate row computed.
- **Also fixed.** The 01:45 commit b093e74 had accidentally reverted 5bfead0's gen54 fixes (full-width repr, no `def Pre` in the spec, the checker sanity check). They are restored.
- **Change (generator only; selection rules unchanged):**
  - up to 30 single-site mutants per task (was 14);
  - up to 8 extra inputs per task, made by moving one integer literal of a gold example's arguments by ±1.
  - Outputs for all inputs are computed by Lean for each program, never copied.
- **The one gate-failure redesign allowed by the PREREG is not used by this change**, because no gate was evaluated. It stays available for a shortcut-gate failure.

---

## AMENDMENT 03 (12-14-2026 02:10 PT): kernel tier definition widened; gate not yet computed; no judge call

- **What happened.** The Amendment 02 build gave 32 quads. 30 had all 4 cells verified, but only **18** were all tier 1 (kernel `decide`/`rfl`), and 12 needed `native_decide`. G1 (≥ 30 tier-1 tasks) is not met. The gate script has not produced any number: it crashed on a missing sklearn before any row was computed, and nothing was looked at.
- **Change.** Tier 1 = any proof checked by the Lean kernel whose `#print axioms` output excludes `Lean.ofReduceBool`, i.e. no compiled evaluation. Tactics tried, in order:
  - `decide`
  - `rfl`
  - `decide +kernel`
  - `simp [program defs]`
  - `norm_num [program defs]`
  - `native_decide` (tier 2, sensitivity only)
- **Same reading.** This is the reviewers' kernel-proof requirement, read precisely: the trusted base is the kernel, not one tactic.

---

## AMENDMENT 04 (12-14-2026 02:25 PT): selection preferences; gate not yet computed; no judge call

- **What happened.** After Amendment 03, 30 of 32 quads were fully verified, but only **23** were tier 1, short of G1 (≥ 30). A count over the eval files, with no labels or scores, shows that the binding constraints are equal RHS length and ≥ 2 shared obligations. Admissible tasks: 32 → 41 without equal length, and → 53 with both relaxed.
- **Change.**
  - Equal RHS length and ≥ 2 shared obligations become **preferences**: candidate pairs are ranked equal-length first, then ≥ 2 shared, then same-site.
  - Each item records `disc_equal_length` and `n_shared`; ≥ 1 shared obligation is still required.
- **Why this does not create a cue.** Each spec text is still both a defect and a control, so spec-length and any other spec-only feature still score exactly 0.5 by construction, and the gate tests them (`val_len`, `spec_len`).
- **Pre-specified sensitivity readout:** the primary analysis restricted to equal-length tasks.
- **Status.** The gate has still not been computed on any bank, so the one shortcut-gate redesign remains unused.

---

## AMENDMENT 05 (12-14-2026 02:45 PT): the one allowed shortcut-gate redesign

- **Gate round 1** (frozen bank sha `1bbb179b…`, 32 tier-1 tasks; `results/round1/`):
  - G1 passed.
  - **G3h, the leave-one-task-out (LOTO) relational forest, failed:** crossed win 0.582 [0.496, 0.664], upper bound > 0.65.
  - Every other row had an upper bound ≤ 0.59. The next highest were the literal-echo rows g3c− and g3a−, both at 0.543.
  - No judge call was made.
- **Redesign (selection only).** For each candidate pair and discriminating input, compute the three judge-visible echo features on the four cells:
  - ±1 literal overlap;
  - exact RHS-token echo;
  - nearest-literal distance.
  The redesign picks the pair and input that **minimise the echo imbalance**, Σ|crossed win − 0.5| over those features. This is ranked before the earlier preferences.
- **Process.** The bank is rebuilt and fully relabelled, then the unchanged gate is re-run.
- **If the gate fails again:** STOP. No judge call; the failure is reported as the finding.
