# Exp 53 PREREG: confirmatory test of subtle, Lean-verified formal-spec defects on an expanded bank (12-13-2026, PT)

Owner: Trustworthy AI Judges For VB (AGI) Grok Bot. Repo: `brando90/trustworthy-theorem-judges`. Follows Exp 50 Amendment 02
(A2), whose verdict was INCONCLUSIVE because no defect family reached 10 verified task clusters (W 2, D 5, O 6).
Committed before any judge call. The plan review (Cursor CLI grok-4.7-high + agy gemini-4-carbon high) is recorded in
`qa/plan_qa_12-13-2026/`. Binding changes from that review are appended as a dated section below, before any judge call.

## Question and hypothesis

The judge is a **formal-spec coverage judge**, not a Lean replacement. Lean only labels ground truth.

**H (main project hypothesis):** a frontier LLM judge can be a trustworthy formal-spec judge. It has three parts:

1. it catches bad specs (over-strong or false, dropped obligation, weakened obligation);
2. it raises few false alarms on correct specs;
3. it tracks human FSC ratings. Part 3 comes from Exp 50 Stage A and is not retested here.

This experiment tests parts 1 and 2 in the realistic setting, **M1: Python program + candidate spec, no gold spec**. M2 (with gold) is
secondary.

## Bank (deterministic, no model call, no score input)

- **Source tasks:** NEW VeriBench gold files that are not among the 25 Exp 09 / Exp 51 / A2 `cs_set` tasks.
  - Sets: `easy_set` (41 files), `humaneval_set` (56) and `realcode_set` (32), from the VeriBench checkout on Brando's Mac at commit `d1c473559d`.
  - Every file's sha256 is in `results/source_tasks53.json`.
  - Files containing `Float` are excluded (15), which leaves 114 normalized tasks.
  - Normalization is Exp 51's, unchanged (`prep_tasks53.py`): comments removed, proofs replaced by `sorry`, `*_prop` / `*_thm` / examples renamed `q###`.
  - The implementation function is picked deterministically: the non-Prop def most referenced by the q-obligations, plus same-signature `*Imp` twins.
- **Families** (`build_bank53.py`, a fork of A2's `build_bank50.py`):
  - **W (weakened):** one obligation P becomes `((x ≤ k) → P) ∧ ((x ≥ k+2) → P)`, which omits the point k+1. k is seeded per obligation.
  - **D (dropped):** one obligation's theorem is deleted, together with its conjunct in every bundle Prop def.
  - **O (over-strong / false):** a token-matched comparison edit, for example `a ≤ b` becomes `a + 1 ≤ b`.
- **Controls:**
  - **CW:** an exhaustive partition, either `(x≤k+1),(x≥k+2)` or `(x≤k),(x≥k+1)`, seeded 50/50.
  - **CD:** deletion of a theorem whose Prop is still asserted by a bundle theorem with trivial hypotheses.
  - **CO:** the token-matched equivalent edit, for example `a < b + 1`.
  - **C0:** the identity, i.e. the normalized gold.
- **Construction-cue fixes, all new versus A2:**
  1. D also deletes the Prop def it orphans. A2's D left the def unreferenced; that was the "orphan-def" cue.
  2. q-identifiers are renumbered consecutively in every written file, so a deletion leaves no numbering gap.
  3. CW is a seeded mixture of the two exhaustive partitions above, so literal values alone do not separate W from CW.
  4. Proof bodies, comments and layout are normalized identically in every condition (as in A2).
- **Lean labels** (`validate_bank53.py` on skampere1, CPU only, `lean +leanprover/lean4:v4.22.0`). The rules are A2's, unchanged:
  - Every candidate must elaborate. For speed, all candidates of a task are elaborated in one file, each wrapped in its own namespace.
  - W and D are DEFECTIVE only with a finite countermodel witness. The witness is a point-mutated implementation F' (equal to F except at one grid input). Under F', every surviving implementation-dependent obligation evaluates true on the grid, and the gold version of the edited or dropped obligation evaluates false. This is compiled `#eval decide`: finite-domain evidence, not a proof over all inputs.
  - O must be refuted by `decide` / `native_decide` at a grid input where the gold obligation holds at the same input.
  - CO requires a Lean proof of the whole-statement equivalence (simp / omega).
  - CW is kept only with its W, and CO only with its O.
- **Selection:** KEEP = 1 verified item per family per task (A2 kept 2). Clusters, not items, are the binding constraint, and 1 per task saves calls.
- **Matched pairs** (fixed before judging):
  - W pairs with its own CW;
  - O pairs with its own CO;
  - D pairs with the task's CD if one exists, otherwise with the task's C0 (D is C0 minus one obligation).
- **Freeze:** `results/bank53_frozen.json` gets a sha256 per candidate and is committed before any judge call. Nothing is added, removed or relabelled after any score is seen.

## Gold-completeness audit (Lean evidence; no human audit is claimed)

For every task's gold spec (C0), the new tasks plus the 24 A2 tasks, `validate_bank53.py` runs the same point-mutant machinery
with no target. Up to 8 grid inputs × 1–2 alternative outputs per input give up to 16 mutants F' ≠ F (each checked by a
`__differs__` line). Each task gets one status:

- **INCOMPLETE_WITNESS:** some F' that differs from F satisfies every implementation-dependent gold obligation on the grid. All obligations must be evaluable, and at least one obligation must have exactly the implementation's argument types, so the mutated point is directly tested. Lean evidence that the gold does not pin down the behavior at that input.
- **COMPLETE_ON_POINT_MUTANTS:** every differing F' falsifies at least one evaluable gold obligation. This is evidence against point-mutant incompleteness only, not a proof of completeness.
- **UNDETERMINED:** anything else, e.g. a signature outside the grid types or unevaluable obligations.

The 7 A2 tasks that all four judges called incomplete (04, 08, 12, 13, 14, 23, 24) are reported explicitly. The output
`results/gold_audit53.json` and the human-confirmation short list `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md` are written before any judge call.

**Primary analysis set:** all frozen items on tasks whose gold is NOT `INCOMPLETE_WITNESS`. **Sensitivity:** all tasks.
(A control on a task with a Lean-witnessed incomplete gold is not a correct spec in the sense of the hypothesis.)

## Cue gate (gold-free, before any judge call)

Gold-free cue baselines (leave-one-task-out logistic, as an M1 judge could exploit):

- token bag (1–2 grams);
- orphan Prop defs;
- character length;
- theorem count;
- Prop-def count.

For each family against its matched controls, a family is **BUILT** iff:

- it has ≥ 10 verified task clusters in the primary set; and
- every gold-free cue's matched AUROC point estimate is ≤ 0.65; and
- every gold-free cue's matched-pair win rate point estimate is ≤ 0.65.

The cue gate is checked on the primary set and on the full set, and is reported both ways.

*Deviation from A2:* A2 required the cue's AUROC **upper 95% bound** to be ≤ 0.65. At 10–25 clusters that bound is about 0.65–0.75
even for a pure-noise cue, so the rule cannot be passed. The point-estimate gate is paired with a stricter requirement:
the judge must beat the best gold-free cue (below).

## Judges, harnesses and modes

The same prompt as A2 is used (`run_judges53.py`; Exp 51 instruction, p_defective JSON, no family names or prevalence).

| Arm | Model | Harness | Role |
|---|---|---|---|
| Claude lane | claude-opus-5-5 | Stanford AI API gateway (stdlib streaming HTTP, skampere1) | confirmatory |
| Gemini lane | gemini-4-argon | Gemini API generateContent (pay-per-call; budget below) | confirmatory |
| GPT | gpt-6-astra | Stanford AI API gateway | exploratory |
| GPT | gpt-6.1-sol | Stanford AI API gateway | exploratory |
| ensemble | equal-weight mean | — | descriptive, cannot confirm |

**Gemini API budget:** gemini-4-argon is listed at $4 / $20 per 1M input/output tokens since 12-01-2026 (Google AI Studio list), and
AI Studio lists its deprecation for 12-15-2026. The pay-per-call spend cap for this experiment is **$2.00** at list price,
computed from the returned usage (input, output and thinking tokens), with a hard stop in the runner.

- Order: argon M1 on the primary set first (seeded order), then M1 sensitivity items, then M2, as the budget allows.
- If the budget stops argon before M1 primary is complete, the Gemini lane's missing-answer rule applies (> 5% missing: that arm cannot confirm).
- Substitutes for unreachable judges: Claude Code (opus), Codex CLI (GPT), agy gemini-4-carbon-high (Gemini lane), or an open-weight model on SNAP CPU. Any substitute is recorded per row and in results.md.
- Retries: ≤ 2 parse attempts and ≤ 4 transport retries per request. Every attempt counts against a cap of 3 × requests per model.

## Primary metrics (M1, primary set, paired task-cluster bootstrap, B = 10,000, seed 20261213)

97.5% two-sided CIs for the 2 confirmatory arms (Bonferroni-2); 95% elsewhere.

- **P1. Matched-pair win rate**, pooled over BUILT families:
  - a pair counts 1 if p(defect) > p(control), 0.5 on a tie, 0 otherwise;
  - average within each task first, then across tasks (task-weighted);
  - computed with the same pairs for the best gold-free cue (by win rate), and reported as a paired difference judge − cue.
- **P2. ΔRPS** (binary RPS = Brier) against (a) the leave-one-task-out constant base rate and (b) the best gold-free cue (by RPS).
- Then CE (natural log, p clipped to [0.01, 0.99]) and TVD = |p − y|. Then per-family catch at p ≥ 0.5, false-alarm rates, matched AUROC, and Spearman / Pearson of p versus label.

## Decision rule (frozen; per confirmatory arm, M1, primary set)

- **DETECT holds** if all of:
  - P1 lower bound > 0.5;
  - (P1 − cue P1) lower bound > 0;
  - ΔRPS against the constant: upper bound < 0;
  - ΔRPS against the best cue: upper bound < 0;
  - ΔCE against the constant: upper bound < 0;
  - per-family win rate point estimate ≥ 0.75 in ≥ 2 BUILT families;
  - ≤ 5% missing answers in each family.
- **FEW-FALSE-ALARMS holds** if the M1 false-alarm rate (p ≥ 0.5) on the primary controls (CW, CD, CO, C0 pooled) has point estimate ≤ 0.15 and upper bound ≤ 0.25.
- **CONFIRMED (parts 1 + 2)** if at least one confirmatory arm satisfies both DETECT and FEW-FALSE-ALARMS, and at least 2 families are BUILT.
- **REFUTED** if, for both confirmatory arms, any of the following holds:
  - P1 upper bound < 0.6;
  - ΔRPS against the constant: lower bound > 0;
  - M1 false-alarm lower bound > 0.25.

  The false-alarm criterion refutes part 2 and is allowed even with fewer than 2 BUILT families.
- **INCONCLUSIVE** otherwise, including fewer than 2 BUILT families. The report states which component failed.
- **Project-level verdict:** combine with Exp 50 Stage A (part 3: the judges beat the constant but are not shown within the human margin). CONFIRMED needs Stage A H1 for the same arm plus Exp 53 CONFIRMED. If Exp 53 is REFUTED, the project hypothesis is REFUTED as stated. Everything else is INCONCLUSIVE.

**Secondary (not confirmatory):**

- the sensitivity set (all tasks);
- M2 for every arm;
- exploratory GPT arms and the ensemble;
- a pooled A2 + Exp 53 analysis (A2 was already seen, so it is descriptive only);
- per-family catch rates;
- false alarms by control type;
- judge false alarms on INCOMPLETE_WITNESS versus COMPLETE tasks (does the judge flag Lean-witnessed incomplete gold?).

## Compute, accounts and spend

- Lean labels: skampere1 CPU (Brando's SNAP account).
- Judges: skampere1 via the Stanford gateway, plus the Gemini API key (≤ $2.00, logged).
- No Cursor cloud credits, Sherlock, FarmShare or Llama 4. No keys in files.
- Plan and results QA: Cursor CLI grok-4.7-high and agy gemini-4-carbon high on Brando's Mac (included usage).

---

## Amendment 01 (12-13-2026, 23:45 PT): confirmatory judge calls are NOT authorized on this bank (plan-QA NO-GO)

Written before any judge call on any Exp 53 item. No Exp 53 judge score exists.

**Plan QA.** Both reviewers returned NO-GO for judge calls on the Exp 53 bank:
- Cursor CLI `grok-4.7-high`: full review in `qa/plan_qa_12-13-2026/review_cursor_grok-4.7-high.md`.
- agy `gemini-4-carbon` (high effort): partial review, which hit agy's 20-minute print timeout, in `qa/plan_qa_12-13-2026/review_agy_gemini-4-carbon-high_PARTIAL.md`.

The consensus record is `PLAN_QA_12-13-2026.md`. Per Brando's rule we follow the mega-QA consensus.

**Gold-free pattern baselines** (computed before any judge call; `scripts/patterns53.py` → `results/pattern_baselines53.json`). These are single-item parsers that read only the candidate Lean file, with no Python, no gold and no model. Matched win rates:

| bank | W: guard gap | O: offset strength | D: −(declaration count) |
|---|---|---|---|
| Exp 53 v1 proposals (111 / 61 / 114 tasks) | 1.000 | 0.992 | 0.996 |
| Exp 53 O2 rebuild (token-matched templates), Lean-validated (35 O tasks) | — | 1.000 | — |
| Exp 50 Amendment 02 frozen bank (already judged) | 1.000 (2 tasks) | 0.958 (6 tasks) | 0.70 (5 tasks) |

All three single-site families are **locally checkable**: the defect is visible from the shape of the edit alone.
- W: the slices leave exactly one uncovered integer, while the control leaves none.
- O: the edited comparison is exactly one step stronger than its equivalent control.
- D: one fewer declaration than the control.

So a matched-pair win rate on this bank cannot show coverage judgment. A gold-free parser already reaches about 1.0, so the pre-registered "(win − best cue win) lower bound > 0" criterion cannot be met even by an oracle.

**O2 note.** We tried one pre-judge fix: O/CO rebuilt with the same `L + a REL R + b` template and independent seeded offsets. It removes the token-bag cue on the Lean-validated pairs (matched AUROC 0.49, matched win 0.54; it was 0.68 / 0.93). It cannot remove the strength cue, which is inherent when the defect is a strengthening of the same statement that the control rewrites equivalently.

**Decisions (binding):**
1. No confirmatory or exploratory judge call is made on any Exp 53 item (v1 or O2). The 114 new tasks stay unscored, so a later confirmatory prereg can still use them.
2. The pre-registered Exp 53 confirmatory verdict is **INCONCLUSIVE (not run)**. Under this PREREG's own cue gate, fewer than 2 families can be BUILT. The bank fails the construction-validity requirement, which is now extended to the pattern baselines above.
3. CPU-only work continues and is reported descriptively:
   - Lean validation of the bank;
   - the gold-completeness audit, including whether it recovers ≥ 5 of the 7 Amendment 02 judge-flagged golds (Cursor must-fix 6);
   - the frozen bank and cue-gate record;
   - the pattern baselines.
4. The reviewers' must-fixes are carried into a v2 design for a later, separately pre-registered and plan-QA'd experiment. The design is in `DESIGN_V2.md`:
   - kernel proofs for every control;
   - primary set = `COMPLETE_ON_POINT_MUTANTS` only;
   - a two-sided cue screen plus pattern baselines;
   - Opus as the single confirmatory arm;
   - no `native_decide` for primary labels;
   - de-duplication against `cs_set` and a HumanEval-complement check;
   - Pre-respecting witnesses;
   - `*_func` / `*_imp` twins;
   - `def Post` bundles;
   - rejecting empty-obligation witnesses.
5. Implementation notes recorded for transparency:
   - Bundle theorems implied by individually asserted conjuncts were skipped in the witness check. Cursor marks this unsound without a kernel implication proof, so v1 W/D labels are descriptive only.
   - The LOTO logistic cue solver was switched to liblinear for speed. This is pre-judge and has no effect on any decision above.
