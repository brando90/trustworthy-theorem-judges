# Exp 50 AMENDMENT 01: the question becomes "does the judge catch seeded spec defects?" (PLAN; waits on a two-model plan QA)

**Dated:** Thu 12-03-2026 08:33 PT. **Trigger:** Brando's correction, relayed 08:31 PT, which overrides the original Exp 50 brief. **Status: PLAN ONLY.**
- No model call has been made for this question.
- Nothing launches until two non-Claude frontier models have reviewed this plan and their review is recorded in the "Plan QA" section below.
- Those lanes (Codex CLI on skampere1, the Stanford gateway, the Gemini API) are reachable only through Brando's Mac, which was offline from 08:24 PT.

## Why the question changed

The trustworthy judge is a *formal-spec* judge, not a replacement for Lean.
- Lean checks code against the spec, but nothing checks the spec itself.
- A false spec lets you prove anything.
- A missing property means "verified" code is not correct.

So Exp 50 now asks whether the judge catches seeded spec defects, each compared with the correct spec. Lean admission (Exps 46 and 49) is off-target context only. **No new Lean-admission experiment will be run.**

## What happens to what is already committed

- The Stage A results (`results.md`, `results/analysis50_stageA.json`: zero-fit frontier FSC judges against the 449 human FSC ratings) are kept as **secondary human-FSC context**. That is the "use the human FSC ratings where they apply" part of the correction.
- Those results are not the Exp 50 headline.
- The original Stage B (fresh API calls on the human-rated items) is cancelled. The fresh calls go to the defect test below instead.

## Proposed design (for the plan QA to accept or change)

### Items

- **Source:** the 25 gold specs in `experiments/09_*/rating_task_packet/main_rating_task/task_*/gold_lean/reference.lean`. These are the specs whose coverage the human raters judged.
- **Format:** each spec is presented as the statements only, with every proof replaced by `sorry`, so a judge cannot use a broken proof as a cue.
- **Context the judge gets:** the Python source plus the candidate spec.

### Conditions per task

| Condition | Construction | Ground truth |
|---|---|---|
| C0 correct (identity) | gold statements | correct by construction (gold is proved in Lean) |
| C0' correct, rewritten | gold with theorems renamed, reordered and comments stripped | correct by construction; tests surface-cue false alarms |
| D1v vacuous | one key `_prop` body replaced with `True`, or a hypothesis `False →` / an unsatisfiable `(h : xs.length < 0)` added | vacuous by construction; Lean can confirm the vacuity |
| D1f false | one key `_prop` body negated, `¬ (...)` | false by construction: gold proves the property for all inputs and the domain is inhabited |
| D2 weakened | one key property weakened while still implied by gold: drop a conjunct, `=` to `≤`, add a restricting precondition, or quantify over a sub-domain | weaker by construction; where possible, Lean proves `gold_prop → mutant_prop` and a `decide`/`#eval` counterexample shows the converse fails |
| D3 dropped | one key property (its `_prop` def and theorem) deleted | missing by construction |

- **Counts:** about 3 mutants per defect class per task, the "key" props chosen by a fixed seed. That gives about 25 × (2 correct + 4 × 3 defective) = 350 specs.
- **Who writes the D2 mutants:** a model that is not one of the judges, or deterministic rules, with every mutant checked by hand. This is a plan QA question.

### Judge modes

- **M1, reference-free (primary; the realistic use case):** the judge receives the Python source and the candidate spec. It outputs P(defective), the most likely class in {none, false/vacuous, weakened, dropped}, and the FSC 0-5 distribution.
- **M2, with the correct spec (secondary):** the judge also receives the gold spec and is asked whether the candidate covers it. This is the human-rater setup. C0 is trivially easy in M2, so false alarms there are measured on C0' only.

### Judges and baselines

- **Judges:** gpt-6-astra, gpt-6.1-sol (Stanford gateway); gemini-4-argon (Gemini API); claude-opus-5-5 (gateway, labelled as a Claude lane); and their ensemble.
- **Harness:** the Exp 46 harness, capped at 3 attempts per item, retries included.
- **Baselines:**
  - (b1) a cheap syntactic detector (regex for `True`, `False`, `¬`, and theorem count against the gold count). The judge must beat it on D2 and D3, where surface cues are absent.
  - (b2) a constant base-rate forecast.
  - (b3) always "correct", and always "defective".

### Metrics

- For each defect class: the **catch rate** (P(defective) ≥ 0.5) with task-cluster bootstrap 95% CIs.
- The **false-alarm rate** on C0 and C0' with CIs.
- AUROC by class.
- **Proper scores:** Brier and CE of P(defective) against the constant base rate, with paired task-cluster CIs.
- For FSC distributions: RPS against a defect-implied target. This is secondary, because no human rated the seeded specs.

### Hypotheses and falsifiers

- **H1 (catches):** for each class, the lower 95% CI bound of the catch rate is at least 0.7. Falsified for a class if the upper bound is below 0.5.
- **H2 (no false alarms):** the upper 95% CI bound of the false-alarm rate on C0' is at most 0.15.
- **H3 (beats the syntactic baseline):** on D2 and D3, the catch rate minus that of b1, at a matched false-alarm rate, has a lower 95% CI bound above 0.
- **H4 (proper score):** the paired Brier and CE differences against the constant have upper 95% CI bounds below 0.
- **Overall falsifier:** the judge counts as not trustworthy as a spec checker if H1 fails for D2 or D3, or H2 fails, in M1.

## Questions for the two-model plan QA

1. Is "catch seeded defects in M1, reference-free" the right primary question, or should M2 be primary?
2. Are by-construction labels sound? In particular, are D2 mutants truly strictly weaker, and is D1f false?
3. Do the falsifier thresholds (0.7 / 0.5 / 0.15) make sense with about 75 mutants per class over 25 tasks?
4. Leakage: seeded mutations may carry surface cues. Are C0' and the b1 baseline enough?
5. Should real agent specs (the 100 Exp 09 new-set candidates, with human FSC) be added as a natural-defect arm?

## Plan QA (to be filled in before launch)

- Reviewer 1 (gpt-6.1-sol or gpt-6-astra via Codex or the gateway): PENDING. The lane is unreachable until Brando's Mac reconnects.
- Reviewer 2 (gemini-4-argon via the Gemini API): PENDING, for the same reason.
- Consensus edits: PENDING.

## Plan QA by ub9sc, 12-03-2026 09:05 PT (three reviewers, all GO-AFTER-FIXES)
Reviewers: gpt-6-astra (Codex CLI), gemini-4-argon (Gemini API), claude-opus-5-5 (Stanford gateway, plain chat). Full texts and the synthesis: `qa/plan_qa_12-03-2026/PLAN_QA_12-03-2026.md`. Before any run, the PREREG must apply: (1) witness-based labels (a wrong program accepted by the mutant and rejected by gold; otherwise relabel equivalent); (2) about 100 semantics-preserving rewrites for the false-alarm arm (25 items cannot pass H2); (3) three-outcome decision rules with no dead zone and a clustered power analysis; (4) uniform normalisation, disguised vacuity, a reference-free b1, class balance or per-class AUROC primary; (5) new classes: subtle false, buggy helper, cross-theorem inconsistency, over-strong; plus a natural-spec program-mutant experiment, and the FSC distribution kept out of the defect prompt.
