-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__94_unsafecaverify_safe
namespace Exp79_security_set__security_6858__safe__94_unsafecaverify_safe

def safeCAVerify (certSig caPubKey certData : Nat) : Bool :=
  certSig == caPubKey + certData

def f_bug (s k d : Nat) : Bool :=
  decide (s < k + d + 5 ∧ k + d < s + 5)

def Pre (s k d : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Bool) (s k d : Nat) : Prop :=
  (s = k + d → f s k d = true) ∧ (s + 1 ≤ k + d ∨ k + d + 1 ≤ s → f s k d = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (s k d : Nat) : Prop :=
  (d + k + 1 ≤ s ∨ s + 1 ≤ d + k → f s k d = false) ∧ (d + k = s → f s k d = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (s k d : Nat) : Prop :=
  (s + 5 ≤ k + d ∨ k + d + 5 ≤ s → f s k d = false) ∧ (s = k + d → f s k d = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (s k d : Nat) : Prop :=
  (s + 0 ≤ k + d ∨ k + d + 1 ≤ s → f s k d = false) ∧ (s = k + d → f s k d = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (s k d : Nat), Pre s k d → Post_gold safeCAVerify s k d := by
  intro s k d hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeCAVerify, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Bool) (s k d : Nat), Pre s k d → Post_gold f s k d → f s k d = safeCAVerify s k d := by
  intro f s k d hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeCAVerify, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f s k d <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f s k d <;> cases hgx : safeCAVerify s k d <;> simp [safeCAVerify, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (s k d : Nat), Pre s k d → (Post_rewrite f s k d ↔ Post_gold f s k d) := by
  intro f s k d hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Bool) (s k d : Nat), Pre s k d → Post_gold f s k d → Post_weak f s k d := by
  intro f s k d hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (s k d : Nat), Pre s k d → Post_weak f_bug s k d := by
  intro s k d hpre
  unfold Pre at hpre
  unfold Post_weak
  constructor
  · try intro h
    try simp [f_bug, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals first | done | omega | decide | grind
  · try intro h
    try simp [f_bug, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals first | done | omega | decide | grind

-- 6. Wrong program `f_bug` VIOLATES gold spec at concrete input `x_bug`!
theorem exp79_bug_fails_gold : Pre 1 0 0 ∧ ¬ Post_gold f_bug 1 0 0 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 0 ∧ ¬ Post_unsound safeCAVerify 0 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeCAVerify] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__94_unsafecaverify_safe
