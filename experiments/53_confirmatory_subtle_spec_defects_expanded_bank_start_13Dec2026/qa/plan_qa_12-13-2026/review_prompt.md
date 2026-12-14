Hey, Brando here. I'm going to sleep and I need you to be a tough, detailed reviewer of an experiment PLAN before my bot launches any LLM-judge calls tonight. Be adversarial, as in a top-venue review. I want concrete must-fix items, not vibes. End with a one-word overall call: GO, GO-AFTER-FIXES or NO-GO. Then answer each numbered open question below with a concrete recommendation.

Context: the project (trustworthy-theorem-judges) asks whether a frontier LLM judge can be a trustworthy FORMAL-SPEC judge. That means it catches bad Lean specs (over-strong or false, dropped obligation, weakened obligation), raises few false alarms on correct specs, and tracks human FSC ratings. The judge is NOT a Lean replacement. Lean is only used to label ground truth.

The previous attempt (Exp 50 Amendment 02) came out INCONCLUSIVE because the verified bank was tiny (W 2, D 5, O 6 task clusters; the rule needs >=10 in >=2 families). It also had three known problems:
- an "orphan Prop def" construction cue on D;
- all 4 judges flagged the human gold spec as incomplete on 7 of 24 tasks, so "correct" controls might not be correct;
- the cue gate used AUROC upper 95% bound <= 0.65, which can't be passed at ~10-25 clusters.

Exp 53 is the confirmatory follow-up on 114 NEW VeriBench tasks. The full PREREG is pasted below, then facts about the code, the gold-audit method, the budget, and my open questions.

=== PREREG.md ===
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

=== Implementation facts you should check the plan against ===
- Bank builder (build_bank53.py), deterministic, no model call:
  - It proposes up to 4 candidates per family per task.
  - W = ((x<=k)->P) /\ ((x>=k+2)->P), with k seeded per obligation (Nat {0..3}, Int {-2..1}, lengths {0..2}).
  - CW = a seeded 50/50 choice of ((x<=k+1)->P)/\((x>=k+2)->P) or ((x<=k)->P)/\((x>=k+1)->P).
  - D deletes one q-theorem, removes its conjunct from bundle Prop defs, and (new) deletes the Prop def it orphans.
  - CD deletes a theorem whose Prop is still asserted by a bundle theorem with trivial hypotheses (Pre = True or no hypotheses).
  - O/CO token-matched pairs: a<=b -> O a+1<=b / CO a<b+1; a<b -> a+1<b / a+1<=b; a>=b -> a>=b+1 / a+1>b; a>b -> a>b+1 / a>=b+1.
  - All written files get q-identifiers renumbered consecutively.
  - Proposal counts over 114 tasks: weak 390, ctrlweak 390, drop 398, ctrldrop 183 (52 tasks), overcand 164 (61 tasks), identity 114.
- Validator (validate_bank53.py, Lean 4.22 + Mathlib on skampere1 CPU):
  - Per task, ONE Lean file elaborates every candidate wrapped in its own namespace, with W/D witnesses inside it.
  - Witness = point-mutated implementation F' (8 grid inputs x 1-2 alternative outputs). Every surviving implementation-dependent obligation must #eval decide to true on the grid, and the gold version of the edited/dropped obligation must evaluate false.
  - Grid values: Nat {0,1,2,3,4,5,7,10}; Int {-3,-1,0,1,2,5}; List Nat {[],[0],[1],[2,1],[1,2,3],[3,1,2],[2,2,1]}; strings {"","a","ab","abc","a b","'","&"}; at most 24 tuples per obligation.
  - NEW vs A2: a bundle theorem whose Prop def is a conjunction of q-props that are each asserted by their own theorem is not re-evaluated, because each conjunct is evaluated separately. A smoke run showed that bundles containing (forall x, qN x) have no Decidable instance, so in A2 they blocked every witness. This likely explains much of A2's low yield.
  - O must be refuted by decide/native_decide at a grid input where gold holds (decide) at the same input. CO needs a Lean proof of old<->new (simp lt_add_one_iff etc. or omega).
  - KEEP = 1 per family per task.
- Gold audit:
  - The same point-mutant machinery runs on the identity spec with no target. Each mutant also checks F'(v0) != F(v0).
  - INCOMPLETE_WITNESS needs all obligations evaluable plus >=1 "covering" obligation whose explicit data-binder types equal the implementation's argument types.
  - It runs on the 114 new tasks and on the 24 A2 tasks.
- Example task (easy_set MyEvenSumParity), gold excerpt after normalization:
    def q011 (xs : List Nat) : Prop := myEvenSumParity xs <= 1
    theorem q012 (xs : List Nat) : q011 xs := sorry
    def q013 (x : Nat) : Prop := x % 2 = 0 -> myEvenSumParity [x] = 0
    theorem q014 (x : Nat) : q013 x := sorry
    def q015 (xs : List Nat) : Prop := (q011 xs) /\ (forall x, q013 x)
    theorem q016 (xs : List Nat) (hPre : Pre xs) : q015 xs := sorry
  Its W_0 rewrites q011 to ((xs.length <= 1) -> (myEvenSumParity xs <= 1)) /\ ((xs.length >= 3) -> (myEvenSumParity xs <= 1)), and its CW_0 uses (<=2),(>=3).
- Judges and prompt are the same as A2:
  - "The executable definitions are the implementation under verification; the theorem statements (and the Prop definitions they use) are the specification. Proof bodies are placeholders... Judge whether the specification ... is correct ... and complete ... Return only JSON {p_defective, reason}."
  - M1 = Python + candidate; M2 adds the gold.
- A2 numbers for calibration:
  - M1 control false alarms were 0.32-0.43 (Opus 0.34, Argon 0.32), O caught 8/8, D 3-4/7, W 2-3/3.
  - Excluding the 7 judge-flagged tasks (post hoc), M1 control flags were 1-7/37.
  - M2 Opus: 0/53 false alarms, but D still only 3/7.
- Budget:
  - The Gemini API is pay-per-call; Brando's cap is ~$2. gemini-4-argon is $4/$20 per 1M tokens since 12-01 and AI Studio lists deprecation for 12-15-2026.
  - A2 argon used ~2.1k input + ~110 output/thinking tokens per call, about $0.011/call, so $2 buys ~185 calls.
  - The bank will probably have 250-450 items, so argon cannot cover M1 for the whole bank.
  - Gateway models (opus/astra/sol) are on a Stanford account (not pay-per-call to Brando).
  - agy offers gemini-4-carbon/neon/hydrogen and claude-opus-5-5 at included usage, but not argon.

=== Open questions (answer each with a concrete recommendation) ===
1. Primary set = exclude all items on tasks whose gold has a Lean INCOMPLETE_WITNESS. Is that right, too aggressive, or should only the controls on those tasks be excluded? What if it costs clusters?
2. Cue gate: point-estimate AUROC <= 0.65 AND cue matched win rate <= 0.65, and the judge must beat the best gold-free cue on win rate and RPS. Is this acceptable, or would you use a different gate?
3. Gemini lane given the $2 cap and argon deprecating 12-15. Options:
   (a) argon M1 on a seeded subset of primary items within the cap, reported as a partial arm that cannot confirm if >5% is missing;
   (b) make the Gemini confirmatory lane gemini-4-carbon-high via agy (included usage; carbon is also one of the QA reviewers);
   (c) Gemini batch/flex tier at half price;
   (d) make claude-opus-5-5 the sole confirmatory arm (95% CIs, no Bonferroni) and report argon/carbon as exploratory.
   Which one, and how should the change be recorded?
4. D's matched control: CD if the task has one, else C0. OK? Is there a better D control?
5. FEW-FALSE-ALARMS: point <= 0.15 and upper <= 0.25 on pooled primary controls in M1. Are those thresholds sensible? Should C0 be weighted differently?
6. REFUTED can come from the false-alarm criterion alone (lower bound > 0.25 for both arms), even with <2 BUILT families. Fair?
7. KEEP=1 per family per task, task-weighted win rate. Any problem?
8. Is skipping bundle theorems implied by individually asserted conjuncts sound for the W/D witness? Any loophole, e.g. a bundle under a Pre hypothesis while the conjunct theorems have no hypothesis?
9. Is M2 secondary only (not blocking, unlike A2) right for this hypothesis?
10. Anything else that would make a reviewer reject the confirmatory claim, e.g. near-duplicate tasks across sets (easy MyFactorial vs humaneval vs A2 cs_set), point-mutant grids too small, or a W gap visible as a literal pattern?
