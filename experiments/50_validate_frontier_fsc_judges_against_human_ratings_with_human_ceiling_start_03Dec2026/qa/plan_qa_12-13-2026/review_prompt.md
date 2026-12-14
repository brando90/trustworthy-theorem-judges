Hi, this is Brando (Stanford PhD, my thesis is on trustworthy LLM judges for formal verification). I need a hard, honest plan review before I spend any judge calls. Please be adversarial; I would rather hear "NO-GO" now than publish a wrong claim.

## The project and my main hypothesis
Repo: brando90/trustworthy-theorem-judges. Main hypothesis: a frontier LLM judge can be a trustworthy FORMAL-SPEC judge. Lean checks code against a spec, but nothing checks the spec itself: a false spec lets you prove anything, and a missing property means "verified" code is not correct. So the judge must (1) catch bad specs (false or vacuous, weakened, missing a property), (2) raise few false alarms on correct specs, and (3) track the human formal-spec-coverage (FSC) ratings. Lean only labels ground truth where it can. Lean admission (does it compile) is NOT the question.

## Evidence I already have
- Human FSC (Exp 50 Stage A): zero-fit frontier judges (gemini-4-argon-high, claude-opus-5-5-high, ensemble) beat the set-aware constant on 449 human FSC ratings (ensemble ΔRPS −0.041 [−0.068, −0.013]); statistically tied with a held-out human (ensemble − human ΔRPS −0.004 [−0.021, +0.015]); gpt-6-astra did not beat the constant.
- Seeded defects (Exp 51): see section 1 of the plan below. With the gold spec visible, judges catch ~99% with ~0-2% false alarms; reference-free they flag 26-60% of correct controls. But the defects were gross (whole-spec `∨ True`, delete all theorems, negated ground tests) and gold edit-similarity alone separates them perfectly.

## The plan you are reviewing (Exp 50 AMENDMENT 02)
# Exp 50 AMENDMENT 02: subtle single-obligation spec defects with edit-matched controls (PLAN; launch only after plan review)

**Dated:** Sun 12-13-2026 17:02 PT. **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot. **Go-ahead:** Brando, relayed 12-13-2026 16:55 PT: finish the project, reach a verdict on the main hypothesis, give a publishability verdict.

**Main hypothesis (Brando, 12-03 correction):** a frontier LLM judge can be a trustworthy *formal-spec* judge. It catches bad specs (false or vacuous, weakened, missing a property), raises few false alarms on correct specs, and tracks the human FSC ratings. Lean labels ground truth only where it can. Lean admission is not the question.

## 1. Why another bank: what Exp 51 settled and what it left open

Exp 51 (ub9sc, 12-03 to 12-08) implemented AMENDMENT 01 with all plan-QA fixes, on a 314-spec bank (188 defects, 126 controls).

| Judge (harness) | M2 detection | M2 false alarms | M1 detection | M1 false alarms |
|---|---|---|---|---|
| gpt-6-astra (Codex CLI) | 186/188 | 1/126 | 181/187 | 76/126 |
| claude-opus-5-5 (Claude Code) | 186/188 | 0/126 | 166/176 | 33/126 |
| gemini-4-carbon-medium (agy) | 185/186 | 3/126 | 182/184 | 56/126 |

- M2 = Python + gold spec + candidate; M1 = Python + candidate (reference-free).
- The weakest family in M1 is dropped properties: AUROC 0.57 / 0.69 / 0.80.
- Verdicts: M2 INCONCLUSIVE for every judge (no failure rule fires, but some families were NOT_BUILT). M1 FAILS for Astra and Carbon-medium, INCONCLUSIVE for Opus.

**Exp 51's own QA says its families are gross, not subtle:**
- "weakened" turns *every* assertion into `P ∨ True`, so it is also vacuous;
- "dropped" deletes *all* theorem declarations;
- "false" negates ground tests;
- gold edit similarity alone gives AUROC 1.000 on vacuous, weakened and dropped;
- the prompt names the defect classes;
- the implementation-versus-specification convention was implicit, which caused M1 domain false alarms.

Over-strong specs were NOT_BUILT. gpt-6.1-sol and gemini-4-argon were never run.

**This amendment tests the realistic hard case:** exactly one obligation is wrong while the rest of the spec is intact, and every defect has a correct control with the same edit shape and size, so edit size and surface cues cannot separate them.

## 2. Bank (deterministic generator `scripts/build_bank50.py`, CPU; seed 20261213)

- **Base:** the normalized gold specs of the 25 Exp 09 tasks, i.e. Exp 51 `bank/task_*/identity.lean`: proofs replaced by `sorry`, names normalized to `qNNN`, comments stripped. Exp 51 hash-pins them.
- **Target obligation:** a *general obligation* is a theorem, or a `Prop` def with its theorem, that has at least one universally bound variable (not a ground test).
- **Selection:** for each operator, walk general obligations in file order from a seeded offset and apply the operator to the first obligation where it is applicable. At most 2 per family per task.

| Family | Operator (one obligation only) | Edit-matched correct control | Label basis |
|---|---|---|---|
| W weakened (non-vacuous) | restrict the domain: `stmt` → `(G x) → stmt`, G a satisfiable restriction on a bound variable (Nat `x ≤ 1`, Int `x = 0`, List/String `x.length ≤ 1`, Array `x.size ≤ 1`) | CW: same position and shape with an always-true guard (Nat/Int `x ≤ x + 1`, List/String `x.length ≤ x.length + 1`, Array `x.size ≤ x.size + 1`) | W is implied by gold and is a named-obligation weakening; whole-contract strictness is not proved (caveat, as in Exp 51). CW is equivalent by construction. |
| D dropped (one property) | delete one general obligation (its theorem, its Prop def if unused elsewhere, its conjunct in any bundle def); every other obligation is kept | CD: delete a redundant-by-construction obligation: the bundle theorem whose statement is the conjunction of retained obligations (where one exists) | D: named obligation missing (redundancy caveat). CD: equivalent by construction. |
| O over-strong / subtly false | tighten one relation or literal in one general obligation: `≤`→`<`, `≥`→`>`, or a literal k→k±1 in the strengthening direction | CO: an equivalent re-expression of the same comparison (`a ≤ b` ↔ `a < b + 1`, `a ≥ b` ↔ `a + 1 > b`, Nat/Int) | O is **Lean-refuted**: `example : ¬ (stmt[x:=v]) := by decide` succeeds for some small concrete v with the reference definitions; otherwise dropped from the bank. CO: arithmetic identity, sound for Nat/Int. |
| C0 identity | normalized gold spec | - | correct |

Expected about 200-300 specs. Actual counts are reported. Families with fewer than 10 task clusters are reported as underpowered. Lean: Exp 51's Lean 4.22.0 + Mathlib runtime on skampere1. Every spec is normalized identically.

## 3. Judges, prompt, modes, caps

- **Judges:**
  - gpt-6-astra and gpt-6.1-sol (Stanford AI API gateway, Exp 46 harness);
  - gemini-4-argon (Gemini API, pay-per-call, capped and counted);
  - claude-opus-5-5 (Stanford gateway, **labelled as a Claude lane**);
  - an equal-weight ensemble, reported but not over-claimed: MoG Exp 06 found a learned mixture does not beat the best single judge;
  - baselines: a cheap pattern-matching detector (b1), a constant base rate, and gold edit similarity (M2 only).
- **Prompt (label-clean, neutral, no demonstrations, no class names, no prevalence):** "The executable definitions are the implementation under verification; the theorem statements (and the Prop definitions they use) are the specification. Proof bodies are placeholders. The domain is the Lean input types as written. Judge whether the specification, as requirements on any implementation, is correct (every stated requirement is true of the intended behavior described by the Python program) and complete (it does not omit or weaken a requirement the intended behavior needs). Return only JSON: {"p_defective": number in [0,1], "reason": one sentence}."
  - This pre-registers the replaceable-implementation and Lean-domain convention that Exp 51 left implicit.
- **Modes:** M1 (Python + candidate) is **primary**; M2 (Python + gold + candidate) is secondary.
- **Repeats and caps:** one repeat per item per mode. At most 2 attempts per request including retries. Hard caps per model: 2 × items × 2 modes, enforced in code. Gemini API spend is logged per call.

## 4. Metrics and decision rule

- **Per family (W, D, O):** catch rate (p ≥ 0.5) with 95% task-cluster bootstrap CIs (10,000 draws, seed 20261213, Wilson envelope at n = clusters, as in Exp 51).
- **False-alarm rate:** on C0 and on matched controls (CW, CD, CO), separately and pooled.
- **Proper scores first:** binary RPS (= squared error), CE (clip 1e-6) and TVD (= |p − y|) of p_defective, paired task-cluster CIs against the constant base rate.
- **Then:** per-family AUROC (defect against its matched controls: the cue-free discrimination), and Spearman.
- **Per judge and mode, literal rule:**
  - FAILS if any family catch-rate upper bound < 0.70, matched-control false-alarm lower bound > 0.15, or the RPS or CE paired difference lower bound > 0.
  - QUALIFIES if every family catch-rate lower bound ≥ 0.70, matched-control false-alarm upper bound ≤ 0.15, and the RPS and CE upper bounds < 0.
  - Otherwise INCONCLUSIVE.
- **Main-hypothesis verdict:**
  - **CONFIRMED** if at least one pre-specified frontier judge QUALIFIES in M1 on this bank (Bonferroni-adjusted for the arms), AND Stage A human-FSC H1 holds (ensemble ΔRPS −0.041 [−0.068, −0.013]), AND that judge does not FAIL Exp 51 M2.
  - **REFUTED** if every frontier judge FAILS in M1 on this bank.
  - **INCONCLUSIVE** otherwise.
  - M2 is reported as the reference-assisted upper bound.

## 5. Open questions for plan review (settled by reviewer consensus, not by Brando)

1. Is M1 the right primary mode, M2, or both required?
2. Are the operators valid labels (W domain restriction; D single deletion despite possible redundancy; O refuted by `decide` at a concrete input)?
3. Do the matched controls remove edit-size and surface cues? Is `x ≤ x + 1` itself a cue?
4. Are the thresholds and the CONFIRMED / REFUTED / INCONCLUSIVE rule right (Bonferroni for "at least one judge"; the uniform ensemble given MoG Exp 06)?
5. Is the budget right (one repeat, 2 attempts, 4 judges × about 250 specs × 2 modes)?

## 6. Plan review record

To be filled in: `qa/plan_qa_12-13-2026/`. No judge call happens before this record is committed.

## Example base spec (normalized gold, task_05_factorial; proofs are `sorry`)
```lean
import Mathlib

namespace MyFactorial

def myFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * myFactorial n

theorem q000 : myFactorial 3 = 6 := sorry

theorem q001 : myFactorial 4 = 24 := sorry

theorem q002 : myFactorial 0 = 1 := sorry

theorem q003 : myFactorial 1 = 1 := sorry

theorem q004 : myFactorial 2 = 2 := sorry

theorem q005 : myFactorial 5 = 120 := sorry

theorem q006 : ¬ (myFactorial 3 = 0) := sorry

theorem q007 : ¬ (myFactorial 4 < myFactorial 3) := sorry

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

theorem q009 : q008 := sorry

def q010 : Prop := myFactorial 1 = 1

theorem q011 : q010 := sorry

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

theorem q013 (n : Nat) : q012 n := sorry

def q014 (n : Nat) : Prop := myFactorial n > 0

theorem q015 (n : Nat) : q014 n := sorry

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

theorem q017 (n : Nat) : q016 n := sorry

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : q018 n := sorry

def myFactorialImp (n : Nat) : Nat :=
  Id.run do
    let mut acc : Nat := 1
    for i in [1:n+1] do
      acc := acc * i
    return acc

theorem q020 : myFactorialImp 3 = 6 := sorry

theorem q021 : myFactorialImp 0 = 1 := sorry

theorem q022 : myFactorialImp 1 = 1 := sorry

theorem q023 : myFactorialImp 5 = 120 := sorry

theorem q024 : ¬ (myFactorialImp 4 = 0) := sorry

theorem foldl_range_mul_aux (n a : Nat) :
    List.foldl (fun b c => b * c) a (List.range' 1 n) = a * myFactorial n := sorry

theorem q025 (n : Nat) :
  myFactorial n = myFactorialImp n := sorry

end MyFactorial
```

## What I need from you (please answer in this structure, plain text, at most ~900 words)
1. VERDICT: GO, GO-AFTER-FIXES, or NO-GO.
2. Is this the right question for my main hypothesis? If not, what is?
3. Is the falsifier right? Could this design produce CONFIRMED or REFUTED for the wrong reason (label errors, cues, redundancy, selection of the best judge, the ensemble)?
4. Answer each of the five open questions in section 5 with a concrete decision (not "it depends").
5. A numbered list of MUST-FIX changes (each one concrete and implementable on CPU with a deterministic script, no human labeling), then NICE-TO-HAVE.
Do not edit any files. Do not run tools. Just review.
