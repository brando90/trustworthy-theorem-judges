-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__126_unsafeoauthredirect_safe
namespace Exp79_security_set__security_6858__safe__126_unsafeoauthredirect_safe

def safeOAuthRedirect (isAllowed : Nat) : Bool :=
  isAllowed == 1

def f_bug (a : Nat) : Bool :=
  decide (1 ≤ a ∧ a < 6)

def Pre (a : Nat) : Prop := True

def Post_gold (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 1 → f a = true) ∧ (a = 0 ∨ 2 ≤ a → f a = false)

def Post_rewrite (f : Nat → Bool) (a : Nat) : Prop :=
  (2 ≤ a ∨ 0 = a → f a = false) ∧ (1 = a → f a = true)

def Post_weak (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 0 ∨ 6 ≤ a → f a = false) ∧ (a = 1 → f a = true)

def Post_unsound (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 0 ∨ 1 ≤ a → f a = false) ∧ (a = 1 → f a = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (a : Nat), Pre a → Post_gold safeOAuthRedirect a := by
  intro a hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeOAuthRedirect, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Bool) (a : Nat), Pre a → Post_gold f a → f a = safeOAuthRedirect a := by
  intro f a hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeOAuthRedirect, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f a <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f a <;> cases hgx : safeOAuthRedirect a <;> simp [safeOAuthRedirect, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Bool) (a : Nat), Pre a → (Post_rewrite f a ↔ Post_gold f a) := by
  intro f a hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Bool) (a : Nat), Pre a → Post_gold f a → Post_weak f a := by
  intro f a hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (a : Nat), Pre a → Post_weak f_bug a := by
  intro a hpre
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
theorem exp79_bug_fails_gold : Pre 2 ∧ ¬ Post_gold f_bug 2 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 1 ∧ ¬ Post_unsound safeOAuthRedirect 1 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeOAuthRedirect] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__126_unsafeoauthredirect_safe
