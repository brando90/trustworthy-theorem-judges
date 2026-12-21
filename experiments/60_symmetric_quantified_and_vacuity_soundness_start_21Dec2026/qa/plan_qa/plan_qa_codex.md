**Reviewer 2 — Exp 60 Plan Mega QA**

**BLOCKERS**

1. **Positional leakage survives the symmetry construction.** All 36 tasks satisfy token-multiset, character-multiset and length equality. However, `randomize_polarity` (lines 361–377) swaps programs and specifications simultaneously, preserving every observable program–specification relationship.
2. Concrete shortcut covering all 36 templates without evaluating Lean:
   - Q01–06 and Q13–18 — validity follows matching numerical order of the swapped program and specification constants.
   - Q07–12 — same rule after treating residue 0 as 4.
   - V01–06 and V13–18 — validity follows opposite numerical order of the swapped program constants and premise residues.
   - V07–12 — validity follows equality between the final program offset base and the premise's lower bound.
3. **The gate is structurally underpowered.** Forty of 42 rows necessarily tie within each task. The remaining two use linear unigram/bigram logistic regression, which inadequately tests program–specification interactions. Add explicit positional and nonlinear interaction baselines before freezing.
4. **Every task admits a single-input shortcut.** I independently Lean-checked that zero inputs expose every defective Q cell. Every valid V cell satisfies both H and C universally, while every defective V cell violates both universally. Evaluating H at zero therefore distinguishes every V label. Redesign the bank with heterogeneous witnesses and genuinely conditional valid implications.

**LEAN VERIFICATION — PASS**

5. Independently compiled all **144/144 cells** using Lean 4.22.0 `--stdin`. All **252/252 declarations** passed with only `propext`, `Classical.choice`, and `Quot.sound`. No forbidden axioms.
6. Additional Lean checks confirmed satisfiable Q antecedents and the V degeneracy above. The V specifications are logically non-tautological over arbitrary outputs, although their program-specific behavior is trivial.

**HARNESS AND STATISTICS**

7. `INSTR60` correctly defines both defect types for full programs. Clarify that M0L conceals the implementation and requests a probability under missing information.
8. M0L byte identity independently passed **72/72 pairs**, with 64 distinct prompts. Prespecify duplicate-response handling and enforce exactly two opposite-label cells per pair.
9. **Gate enforcement fails open.** Missing cells can produce NaN bounds that escape `> CAP`. Require 144 unique, complete cells, finite bounds, immutable gate receipts, and matching bank hashes before judge calls. Replace safety-critical Python assertions with explicit exceptions.
10. Enforce the 0.65 threshold separately for Q and V. Currently family failures are diagnostic only.
11. Binary ranked probability score, clipped cross-entropy (ε = 10⁻⁶), and Clopper–Pearson formulas are correct. Exact binomial coverage assumes independent trials, questionable with six repeated templates.
12. Prespecify paired task-level resampling, template-level sensitivity, missing-output handling, multiplicity correction, and quantitative H60b/H60c criteria. Distinguish total variation distance from expected calibration error. The supplied analyzer ends mid-function, so downstream implementation remains unverified.

**TLDR-end:** [Exp 60: Reviewer 2] The Lean labels pass, but deterministic shortcuts undermine the intended reasoning measurement. Redesign before freezing. No Round-1 gate or judge calls ran.

VERDICT: NO-GO