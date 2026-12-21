## 1. Verdict
**GO-AFTER-FIXES.** The design is sound; two of the three pre-registered falsifiers are mathematically dead as written.

## 2. Right question, real falsifier?
Yes on the question — program-body dependence under an unidentifiability construction is exactly the right Reviewer-2 probe, and the byte-identity invariant is the correct way to enforce it. But the falsifiers are partly vacuous (below), so H57a as stated cannot fail for the reason you think.

## 3. Fixes before any judge call
- **Crossed-win null is 0.5, not 0.** Since `stub(P_A)==stub(P_B)`, the two cells in a pair are *byte-identical prompts*. "Win rate ≤ 0.10" is not collapse — random tie-breaking gives ~0.5; ties-as-losses gives ~0. Pre-specify tie handling (ties = 0.5) and test *departure from 0.5*, not from 0.
- **Dead leakage falsifier.** For identical-prompt pairs with labels {0,1}: RPS = 0.25 + (p−0.5)², so ΔRPS(M0L vs const) ≥ 0 identically. "`< −0.05`" is unachievable. Use within-pair discrimination (AUC/sign test) as the leakage detector instead. Note also that `|ΔRPS| ≤ 0.02` and mean`|p−0.5| ≤ 0.10` are algebraically linked, not independent evidence.
- **CE is undefined at p∈{0,1}.** Pre-register clipping ε; otherwise ΔCE thresholds (0.05/0.15) are meaningless.
- **Forced-choice confound.** If INSTR54 disallows 0.5/abstain, "overconfidence" is unidentifiable from format compliance. Audit the prompt and state this, or add an abstention arm.
- **Effective N = 64 distinct prompts, not 128**; declare temperature/seed, and check gateway caching (duplicates may fake determinism).
- Multiplicity across 3 models × 3 hypotheses uncorrected; CP at 9/9 is [0.664, 1.000] — declare uninformative.
