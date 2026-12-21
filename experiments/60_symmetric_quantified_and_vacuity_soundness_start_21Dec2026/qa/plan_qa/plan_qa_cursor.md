## Reviewer 2 — Exp 60 Plan Mega QA (pre–Round-1)

**Seat:** Cursor/Grok (Reviewer 2). **Scope:** `/tmp/exp60_plan_bundle.md` only; no judge calls; Lean bank not executed here.

### 1) Token-Multiset-Symmetric 2×2
Eliminates Exp 58/59 bag leaks: for fixed `P`, `(P,S_A)` vs `(P,S_B)` share token/char multisets, lengths, `lit_*`, and **(1,2)-gram** bags — spot-checked on Q-A/Q-C/V-A.  
**Residual leak:** polarity randomization does **not** remove matched order (valid = aligned swap of branch/residue constants). Spec **trigrams** differ (`1 ) ∧` vs `2 ) ∧`); program bigrams differ at `N else` vs `N let`. Handcrafted `feats()` are **constant on all 4 cells**, so the 42-row gate is mostly a symmetry regression test, not an order-cue detector.

### 2) 36 Lean tasks (design)
Q/V 2×2 semantics, V sat + non-tautology + defective unsat/`¬C`, and axiom whitelist `{propext, Classical.choice, Quot.sound}` look right; no `False→` syntax vacuity.  
**Caveat:** soundness is script-claimed, not kernel-proven in this review. Sanity `by decide` may trip `ofReduceBool` under the same whitelist.

### 3) INSTR60 / M0L / gate / stats
INSTR60 matches labels (false ∨ vacuous). Gate: once, `B=10000`, seed `20261221`, UB≤0.65, hard stop — good. Primary RPS + clipped CE (`eps=1e-6`), TVD/ECE, Clopper–Pearson 4/4, task-cluster bootstrap — good **if** labels/units are clean.  
**Blocker — M0L:** each `(stub,S_k)` is emitted twice (`__A__` / `__B__`) with **opposite labels** for byte-identical prompts. Identity checks only assert shared SHA, not label consistency → paired `M1L−M0L` / H60a are ill-posed; also doubles API calls (144 vs 72 unique).

### 4) Fixes before freeze / Round-1
1. **Blocker:** one M0L row per `(task,spec)` (72 total); define pairing by `prompt_sha256`; don’t score conflicting `y`.  
2. **Major:** add ≥1 order/positional scorer to Round-1 (e.g. residue-order / first-conjunct trigram, or numeric-order alignment) so the gate can fail for LLM-salient order cues.  
3. **Major:** run `build_bank60.py` on Lean 4.22; replace sanity `decide` if whitelist breaks.  
4. **Minor:** state RPS/CE clustering unit (cell vs task); pin `run_judges53` import path.

VERDICT: GO-AFTER-FIXES

**TLDR-end:** [exp60: Plan Mega QA] TMS kills bag/length cues but not order; M0L duplicate opposite labels block stats — fix those, then gate.
