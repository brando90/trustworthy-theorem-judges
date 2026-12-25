-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__30_unsafeuidisolation_safe
namespace Exp79_security_set__security_6858__safe__30_unsafeuidisolation_safe

def safeUidAccess (requester owner : Nat) : Bool :=
  requester == owner

def f_bug (u o : Nat) : Bool :=
  decide (u < o + 4 ∧ o < u + 4)

def Pre (u o : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (u = o → f u o = true) ∧ (u + 1 ≤ o ∨ o + 1 ≤ u → f u o = false)

def Post_rewrite (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (o ≥ u + 1 ∨ u ≥ o + 1 → f u o = false) ∧ (u = o → f u o = true)

def Post_weak (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (u + 4 ≤ o ∨ o + 4 ≤ u → f u o = false) ∧ (u = o → f u o = true)

def Post_unsound (f : Nat → Nat → Bool) (u o : Nat) : Prop :=
  (u ≤ o ∨ o + 1 ≤ u → f u o = false) ∧ (u = o → f u o = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (u o : Nat), Pre u o → Post_gold safeUidAccess u o := by
  intro u o hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safeUidAccess, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safeUidAccess, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safeUidAccess, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Bool) (u o : Nat), Pre u o → (Post_rewrite f u o ↔ Post_gold f u o) := by
  intro f u o hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (u o : Nat), Pre u o → Post_weak f_bug u o := by
  intro u o hpre
  unfold Pre at hpre
  unfold Post_weak
  constructor
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide

-- 4. Wrong program `f_bug` VIOLATES gold spec at concrete input `x_bug`!
theorem exp79_bug_fails_gold : Pre 0 1 ∧ ¬ Post_gold f_bug 0 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 ∧ ¬ Post_unsound safeUidAccess 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeUidAccess] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__30_unsafeuidisolation_safe
