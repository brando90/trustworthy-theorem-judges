# 12-03-2026 — Prospective Exp52 feasibility: NOT_BUILT

12-03-2026. Read-only source inspection and deterministic inventory; no natural-spec judge calls, no Lean-admission experiment, no human-FSC-derived labels. The prospective protocol remains in Exp51 PREREG. All 100 candidate paths and SHA-256 hashes are in results/natural_inventory.json. Validated replacement-program labels: **0**, below the required **40**.

The missing input is a validated semantic interface mapping, not the candidate files. Candidate declarations combine implementations, reference definitions, helper properties, equivalence theorems, domain predicates and examples. A wrong-program witness must satisfy every retained specification obligation while leaving the intended reference fixed. Replacing every function with the same wrong implementation can make equivalence hold trivially; the original Exp51 deletion interpretation issue demonstrates why that shortcut is not a valid generic natural-spec labeler.

A concrete interface mismatch is visible even within factorial:

- Gold `task_05_factorial/gold_lean/reference.lean` models the natural-number core.
- Candidate `task_05_factorial/agent_lean/agent_1.lean` defines `prog : Int → Except String Int`, with a negative-input error message and a separate `myFactorial : Nat → Nat` core.
- Candidate `task_05_factorial/agent_lean/agent_2.lean` defines `prog : Int → Option Int`, a natural helper, and an integer-valued `myFactorial`, with distinct precondition and implementation-equivalence declarations.

These are source readings, not judgments that either candidate is incomplete or over-strong. Testing only the candidate's implementation against examples would measure implementation behavior, not whether its specification admits a separate wrong program. Regex substitution would not establish a semantics-preserving mapping between Nat, Int, Option and Except interfaces. Likewise, a failure to find a wrong program is not a correct/complete label.

No correct-alternative bank and validated mapping covering 40 candidates was completed in this run. Therefore no Exp52 model comparison, human RPS/CE/TVD result, or semantic label is claimed. This feasibility limit does not assert that the study is impossible. Suggested follow-up/QA: gpt-6-astra high, read-only Codex CLI, to inspect a hand-written interface contract before any new candidate labels; Lean/Python must then validate witnesses. That is a suggested handoff, not a launched job.
