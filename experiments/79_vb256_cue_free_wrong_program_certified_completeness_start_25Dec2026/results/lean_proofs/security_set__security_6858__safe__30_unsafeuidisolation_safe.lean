-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__30_unsafeuidisolation_safe
namespace Exp79_security_set__security_6858__safe__30_unsafeuidisolation_safe

def safeUidAccess (requester owner : Nat) : Bool :=
  requester == owner

def f_bug (u o : Nat) : Bool :=
  decide (u < o + 4 ∧ o < u + 4)

def Pre (u o : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (u = o → f u o = true) ∧ (u + 1 ≤ o ∨ o + 1 ≤ u → f u o = false)

def Post_rewrite (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (o + 1 ≤ u ∨ u + 1 ≤ o → f u o = false) ∧ (o = u → f u o = true)

def Post_weak (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (u + 4 ≤ o ∨ o + 4 ≤ u → f u o = false) ∧ (u = o → f u o = true)

def Post_unsound (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (u + 0 ≤ o ∨ o + 1 ≤ u → f u o = false) ∧ (u = o → f u o = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (u o : Nat), Pre u o → Post_gold safeUidAccess u o := by
  intro u o hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeUidAccess, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Bool) (u o : Nat), Pre u o → Post_gold f u o → f u o = safeUidAccess u o := by
  intro f u o hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeUidAccess, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f u o <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f u o <;> cases hgx : safeUidAccess u o <;> simp [safeUidAccess, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Bool) (u o : Nat), Pre u o → (Post_rewrite f u o ↔ Post_gold f u o) := by
  intro f u o hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Bool) (u o : Nat), Pre u o → Post_gold f u o → Post_weak f u o := by
  intro f u o hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (u o : Nat), Pre u o → Post_weak f_bug u o := by
  intro u o hpre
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
theorem exp79_bug_fails_gold : Pre 0 1 ∧ ¬ Post_gold f_bug 0 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 ∧ ¬ Post_unsound safeUidAccess 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeUidAccess] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__30_unsafeuidisolation_safe
