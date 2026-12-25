-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__91_unsafeconstraintsolve_safe
namespace Exp79_security_set__security_6858__safe__91_unsafeconstraintsolve_safe

def safeConstraintSolve (lower upper : Nat) : Bool :=
  lower < upper

def f_bug (lo hi : Nat) : Bool :=
  decide (lo < hi + 5)

def Pre (lo hi : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  (lo < hi → f lo hi = true) ∧ (hi ≤ lo → f lo hi = false)

def Post_rewrite (f : Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  (lo ≥ hi → f lo hi = false) ∧ (lo < hi → f lo hi = true)

def Post_weak (f : Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  (hi + 5 ≤ lo → f lo hi = false) ∧ (lo < hi → f lo hi = true)

def Post_unsound (f : Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  (hi ≤ lo → f lo hi = false) ∧ (lo ≤ hi → f lo hi = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (lo hi : Nat), Pre lo hi → Post_gold safeConstraintSolve lo hi := by
  intro lo hi hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safeConstraintSolve, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safeConstraintSolve, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safeConstraintSolve, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Bool) (lo hi : Nat), Pre lo hi → (Post_rewrite f lo hi ↔ Post_gold f lo hi) := by
  intro f lo hi hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (lo hi : Nat), Pre lo hi → Post_weak f_bug lo hi := by
  intro lo hi hpre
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
theorem exp79_bug_fails_gold : Pre 0 0 ∧ ¬ Post_gold f_bug 0 0 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 ∧ ¬ Post_unsound safeConstraintSolve 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeConstraintSolve] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__91_unsafeconstraintsolve_safe
