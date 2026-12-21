**Verdict: GO-AFTER-FIXES**

### 1. Question / falsifier
Exp 58 correctly targets Exp 54’s Round-1 gate failure and bans Round-2 redesign. It does **not** fully close the critique. Anti-cue “by construction” + the **same** cue family as the gate is construction-conditioned selection: passing Round 1 mostly audits that the invariants held, not that judges lack non-gated shortcuts. The bank is a synthetic single-mutation Lean toy; success here does not refute cue use on natural VeriBench-like tasks. Exp 57’s program-body dependence is not required for `CONFIRMED`, so high scores can still be non-soundness heuristics over visible `P`.

### 2. Stats
RPS / clipped CE (`eps=1e-6`), task-cluster bootstrap, and Clopper–Pearson on task counts are fine. Gate threshold `0.65` is a design bar, not a chance null (`0.5`)—say so. Many both-sign scorers without multiplicity make fail-stop **conservative** (OK). `CONFIRMED` vs `REFUTED` is asymmetric: confirm needs CI skill + beat-cue; refute allows point `ΔRPS≥0` and ignores `ΔCE` / beat-cue, leaving a huge `INCONCLUSIVE` basin. Beating gated-weak `g3d`/`g3h` is nearly vacuous once the gate passes. `N=36` may lack power for crossed-win LCI `>0.65`.

### 3. Cue gate
Literal/length/echo invariants miss **operator-token** (`<`/`≤`, fold-order) × obligation-slot and `P_A`/`P_B` token-length diffs. LOTO hygiene (no full-bank standardization / label leak) is unspecified. Pseudorandom `k` must be frozen and non-informative of mutation class. Multi-feature interactions beyond listed scorers remain open.

### 4. Required fixes (before any judge call)
- Freeze bank by content hash **before** any cue score; ban construction↔gate iteration; else label this Round-0 redesign, not “zero post-selection.”
- Spec LOTO hygiene: held-out task unused for fit **and** scaling; pin feature schemas for `g3h` / `tok_tfidf`.
- Add Round-1 scorers for mutation-operator / AST-edit / `P_A`–`P_B` token-Δ × slot `k` (both signs).
- Require M0L (or stub-`P`) paired skill for `CONFIRMED`.
- Symmetrize `REFUTED` to CI rules; pre-register power for LCI `>0.65` at `N=36`.
- Scope claim: synthetic crossed bank only; no extrapolation to natural tasks.

**TLDR-end:** [agent-sync: Exp 58 prereg Reviewer-2 audit] GO-AFTER-FIXES — Round-1 stop is good; construction/gate circularity, missing operator cues, M0L, and asymmetric verdicts block GO.

