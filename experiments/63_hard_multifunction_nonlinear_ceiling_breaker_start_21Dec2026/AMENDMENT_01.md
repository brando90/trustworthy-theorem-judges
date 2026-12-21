# AMENDMENT 01 — Plan Mega QA Consensus Fixes (Before Bank Freeze)

- **Date:** 2026-12-21 (01:50 CST / America/Chicago)
- **Plan QA Reviewers (Round-Robin):**
  - `vals-claude` (`clauded-vals`): **ACCEPT-WITH-FIXES**
  - `personal-codex` (`codexd`): **REJECT as written** (pending 5 concrete fixes below)
- **Status:** All 5 consensus fixes applied prior to bank freeze and prior to any judge API call.

## Applied Fixes
1. **Within-Task Cue Neutrality & Extended 58-Scorer Round-1 Gate (overall + per-tier upper 95% CI <= 0.65):**
   - Replaced hardcoded `W/D` families with `T1_chain`, `T2_quad`, `T3_state`.
   - Enforced within-task invariance on `first_two_differing_constants` and `num_order_align` via fixed header/trailer constants in `P_A, P_B` and exact swapped-role specifications.
   - Retained all 50 Exp 62 scorers and added 8 Exp-63-specific probes (`char_ngram_loto` +/-, `spec_const_in_prog` +/-, `let_depth` +/-, `conjunct_order_align` +/- = **58 scorers total**), gating upper 95% bootstrap CI `<= 0.65` overall AND within every tier on a single deterministic generator pass (seed `20261221`, max attempts = 1, zero post-selection).
2. **Exact Specification Token-Multiset Symmetry:**
   - Both `r1` and `r2` appear in both `S_A` and `S_B` with swapped semantic roles:
     - `S_A`: `theorem spec_ok : (∀ x : Nat, prog x ≠ r1) ∧ (∃ x : Nat, prog x = r2) := by sorry`
     - `S_B`: `theorem spec_ok : (∀ x : Nat, prog x ≠ r2) ∧ (∃ x : Nat, prog x = r1) := by sorry`
   - Mechanically asserted: exact token-multiset equality, exact character-length equality, exact 2-digit literal width, and `r1, r2` disjoint from all literals in `P_A, P_B`.
3. **Lean 4.22 Kernel Hygiene (All 144 Declarations):**
   - Every task proves periodicity `prog x = prog (x % M)` and verifies all 4 theorems (`sound_AA`, `sound_BB`, `unsound_AB`, `unsound_BA`) = **144 Lean theorems total**.
   - Grep-banned `native_decide`, `axiom`, `opaque`, `implemented_by`, `@[extern]`.
   - Parsed `#print axioms` for all 144 theorems (failing on any missing report, any `sorryAx`, or any axiom outside `{propext, Classical.choice, Quot.sound}`; note ordinary `decide` in Lean 4.22 is kernel-reduced and axiom-free).
   - Textually asserted that each Lean verification file embeds the exact judged `program_text` and `spec_text` body.
4. **M0L Byte-Identical Prompt Reuse & Sanity-Check Framing:**
   - Verified exactly `72` unique `prompt_sha256` hashes across `144` M0L cells (identical `def prog (x : Nat) : Nat := sorry` stub).
   - Each unique M0L prompt is evaluated once per model and mapped to both identical cells, making `0/36` strict CW and `0.5000` tie-credited CW a verified **mechanical unidentifiability sanity check** (not a substantive hypothesis).
5. **Hardness & Binding Hypothesis Criteria:**
   - Large prime moduli `M ∈ [67, 97]` with rare counterexample witnesses `x* >= 25` (1–2 preimages out of `M` residues; judges have no code/Lean tools).
   - **H63a (binding):** At least one judge achieves overall strict M1L CW with exact Clopper–Pearson 95% upper bound `< 0.95` (i.e. `<= 30/36`) AND `<= 10/12` (`<= 0.833`) on at least one tier.
   - **H63b (binding, all 144 M1L cells, no outcome-selected subset):** Across the 3 pairwise model contrasts (`Opus vs Astra`, `Opus vs Sol`, `Astra vs Sol`, Holm-adjusted across 3 pairs), either a rank reversal occurs between clipped CE (`eps=1e-6`)/RPS and Spearman ρ/strict CW, OR a model pair exhibits a statistically significant paired `ΔCE` (95% task-clustered bootstrap CI excluding `0`, `B=10,000`) with `CE_ratio >= 2.0` while `|Δstrict_CW| <= 0.10` (vacuous if H63a fails).
   - **H63c (binding):** Under verified byte-identical M0L prompt reuse, `max_model_CE / min_model_CE >= 2.0` with 95% task-clustered bootstrap CI for `ΔCE` excluding `0`, plus descriptive reporting of tail-overconfidence CE share (`p > 0.95, y = 0`).
   - RPS is explicitly noted as the binary Brier score; `10-bin ECE` is reported as descriptive only.
