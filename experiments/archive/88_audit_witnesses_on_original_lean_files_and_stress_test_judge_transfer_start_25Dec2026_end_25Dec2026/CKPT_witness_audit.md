# Witness and transfer audit (12-25-2026)
Created: 12-25-2026 20:36 CST
Last updated: 12-25-2026 21:25 CST

## Goal
Test proposed failures against actual Lean obligations and assess sensitivity to refitting.

## What ran
Codex checked the design at 69a2670f, published the protocol at ad25ac33 and ran the public-data analysis locally. One codexd-vals reviewer assessed 73435789. The [results](results.md) record the corrections and exploratory follow-ups. No model API spending or collection. No running study jobs remain.

## Results
Lean checked 92 initial claims and five additional claims. All four regenerated original proof modules matched the checked bytes. The 11 model disagreements produced no complete file certificate. A specification with two maximum ratings excludes input 11. A separate construction passes the reference postcondition and nine base-function examples yet fails the test at 8. Averaging beat both the six-feature RPS fit and the fitted mixture across 625 overlapping deletions in each direction. All 5,408 optimizer calls succeeded. Independent refits reproduced the aggregate results byte for byte.

## Stuck / blocked
A duplicate replay timed out on the unchanged graph proof after the first complete run passed. The new checks ran separately. The original graph has ill-typed helpers. The 40 excerpts have inconsistent proof visibility. The sealed cohort remained closed.

## Next steps
Hold submission. An independent evaluation needs disjoint task families, solvers and raters, an audited definition of which obligations are shown, and fixed comparisons before opening outcomes. Keep the original 11 program claims unresolved wherever the recorded checks do not decide them.

## Brando to-do
Separate authorization is still required for the independent human study. There is no request to change prior ratings or the reference files.
