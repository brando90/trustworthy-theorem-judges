**Verdict: GO-AFTER-FIXES**

### 1. Question & FM rigor
The Q/V split and crossed 2×2 are the right ceiling-breaker after Exp 54’s concrete I/O saturation. Kernel labels, axiom audit, and program-dependent `H(f x)` vacuity are scientifically on-target for “formal-spec defect ≠ concrete eval.”

**Blockers:** Matching-cell “sound **and** non-vacuous” is V-shaped but written as universal—Q match cells need sound-only; V needs explicit match `∃x, H(f x)` **and** mismatch `∀x, ¬H(f x)` on the **same** `H`. Freeze mutual exclusivity (no Q task that is also vacuous). Stipulate vacuity as a **spec defect** even when the implication is true—reviewers will attack this.

### 2. Cue-gate & stats
Round-1 hard gate, freeze-before-gate, exact nulls `0.500` / `1/6`, RPS + clipped CE, TVD/ECE as non-primary, and M1L−M0L paired ΔRPS are solid.

**Blockers:** H59a’s AND-stack (`ΔRPS`, `ΔCE`, 4-edge LCI `>0.65`, strict LCI `>0.35`, M1L≻M0L) is underpowered at `n=16` strata and leaves a huge INCONCLUSIVE band—state primary endpoint (overall `N=32`, RPS-first) and treat strata as exploratory **or** cut thresholds. H59b’s `RPS>0.02` is **not** an accuracy-ceiling break (conflates calibration with discrimination); use strict win `<1` (and/or RPS vs Exp-54-scale floor) only. Predeclare continuous-score assumption for the `1/6` null; add Lean-native cue scorers (`→`/`False`/`0` token cues, quantifier depth).

### 3. Required fixes (≤5)
- Split match-label proof obligations: Q = `T`; V = `T ∧ ∃H` (match) / `∀¬H ∧ ∃¬C` (mismatch); ban Q∩V.
- H59a: primary = overall RPS (+ M1L−M0L); strata exploratory; publish INCONCLUSIVE region.
- H59b: drop `RPS>0.02` OR redefine as calibration headroom, not ceiling-break.
- Extend Round-1 gate with Lean structural cues; keep `UCI≤0.65`, zero redesign.
- One primary proper score for confirm/refute; others secondary (or correct multiplicity).

`[p 8/10]`

**TLDR-end:** [agent-sync/expt59: Reviewer-2 audit] — **GO-AFTER-FIXES**; design sound, fix Q/V label contracts, H59a power, and H59b RPS misuse before freeze/judges.

