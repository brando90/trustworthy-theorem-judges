You are a plan reviewer (date 12-03-2026). Review PLANS, not code or numbers. No tools or files are needed: everything you need is below. Reply in plain text, under 900 words.

PROJECT GOAL (from the researcher, Brando Miranda, in his words below). Models write formal specs (Lean 4 theorem statements) and that is where trust is made; Lean checks code against the spec and nothing checks the spec. A false/inconsistent/vacuous spec lets you prove everything; a missing property means verified code can still be wrong. A formal-spec judge scores model-written specs against the human-written gold specs of VeriBench. It is NOT meant to beat or replace Lean. Earlier experiments (Lean admission: does Lean accept a file) were the wrong question and are now context only.

## What this project is and is not (Brando, 12-03-2026)

**The goal in one line:** make the formal specifications that AI models write trustworthy, by building a formal-spec judge that checks a model-written spec against the human-written gold specs of VeriBench. We are not trying to beat or replace Lean.

Brando, 12-03-2026 (voice): "the one part that cannot be made automatically by Lean is writing the axioms or the formal specs, the improvement theorems." "If the theorem is false, we can prove everything." "If there's a formal spec that is missing, then we can't guarantee the code is actually correct, which is the whole point of the project, that verification can give us more trustworthy code than tests." "Once the models are creating the axioms or the improvement theorems, then they're creating the trust itself. So we need to make sure that they're creating the right trust. That's why we're creating this formal spec judge and comparing it with the answers we wrote in VeriBench." "We're not trying to beat Lean."

- **Where trust is made:** when a model writes the Lean theorem statements (the formal spec), it decides what "correct" means. Lean then checks the code against that spec and nothing else checks the spec.
- **Failure cases the judge must catch:** a spec that is false (even if hard to detect), inconsistent (it lets you prove `False`, so everything is provable) or vacuous (true for the wrong reason); a spec that is weakened or incomplete, or a missing property (a theorem or pre/postcondition that should be there), so "verified" code can still be wrong.
- **What the judge is compared with:** the human-written gold specs in VeriBench and the human ratings of formal specification coverage (FSC), and, where it can be built, seeded spec defects with known labels.
- **What counts as on-target work:** an experiment tests whether a judge tells good from bad or incomplete formal specs. Predicting whether Lean accepts a file, or whether a prover succeeds, is not the goal. Lean is used only to label ground truth where it can (for example, a spec that proves `False` is inconsistent; a wrong program that the spec accepts shows the spec is incomplete).
- **Before a new experiment:** write its question, hypothesis, falsifier and decision rule, and check that the question is the one above. Run quality assurance on the plan first, not only on the numbers and code afterwards.


PLAN A (trustworthy-theorem-judges, Exp 50 amendment):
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



PLAN B (cert-judge, next experiments from Exp 90):
 (cert-judge, seeded spec-defect ladders)
All use the VeriBench gold specs. Judge: a frontier reference judge (gpt-6-astra, claude-opus-5-5, gemini-4-carbon-high), prompt H4 and AGENTS.md:39 plus a baseline (edit similarity). Metrics: detection rate and false-alarm rate per defect type, with task-cluster bootstrap CIs. Human ratings enter only as a secondary check. Reuse E42's Lean-validated probes (archive/42_*, 194 probes) and extend.

1. Bug-injection ladder (levels 0-5, on spec statements, not only implementation defs). H: the score decreases with level for each judge. Falsifier: a reversal rate above 10% of ladders, or the judge loses to edit similarity. Rule: a judge passes only if it beats the edit-similarity control on every ladder family.
2. Spec-removal ladder, per judge (P3 per-judge is currently unmeasured, README.md:117). H: the score falls monotonically as theorems are dropped. Falsifier: weak monotonicity below 80%, or a flat score after more than half of the theorems are removed. Rule: the judge fails if it cannot flag a missing property.
3. Vacuous and false spec insertion (True-postcondition, reflexive equality, premise assumes conclusion, contradictory hypotheses, so the theorem is provable but empty). H: the judge scores these below the gold-equivalent. Falsifier: the false-accept rate exceeds 0.10 on any family. Rule: any such family blocks certification.
4. Dropped-property test on natural model-written files (compare the agent spec to the gold, with one gold property deleted from the agent file). H: the judge flags the missing property above chance. Falsifier: the flag rate of a judge-free baseline is not significantly lower. Rule: report the per-property recall.
5. Gaming control (FUTURE_STEPS.md:81-83): score-inflated attackers versus the judge, as in archive E43.
6. Keep human gold-spec ratings only as a realism check on the ladders (75/85 style), not as the search target. Hold proxy search (78, 82, 88) and rater-budget runs (79, 83) until 1-4 exist.



YOUR TASK. Decide whether PLAN A and PLAN B, as written, test whether a judge catches wrong or incomplete formal specs. Answer:
1. VERDICT for each plan: SOUND / SOUND-WITH-FIXES / NOT-SOUND for that question, one sentence why.
2. Are the by-construction labels valid (is each 'weakened' mutant really weaker, each 'false' mutant really false, each 'vacuous' one really vacuous, is the 'dropped property' really missing)? Name any mutation that breaks.
3. Is the falsifier of each hypothesis able to show the judge is NOT trustworthy? Are the thresholds and sample sizes (about 75 mutants per class over 25 tasks) sound? Give corrected numbers if not.
4. Leakage and shortcuts: can a judge pass by surface cues (syntax, theorem count, comments, renamed theorems)? Are the baselines enough?
5. Gaps: which failure cases from the goal are NOT tested (false-but-hard-to-detect specs, inconsistency that needs real reasoning, missing properties that need domain knowledge, specs that are subtly too strong/over-constrained)? What single experiment would you add?
6. Does any part still drift into 'predict Lean admission' or 'match human rating distributions' as the headline? Say what to cut or demote.
7. LAUNCH DECISION: GO, GO-AFTER-FIXES (list the fixes, most important first), or STOP.
Begin your reply with a line 'REVIEWER: <your model name and harness>'.
