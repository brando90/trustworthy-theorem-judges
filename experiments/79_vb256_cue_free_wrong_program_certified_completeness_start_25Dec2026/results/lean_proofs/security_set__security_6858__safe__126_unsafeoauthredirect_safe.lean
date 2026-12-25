-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__126_unsafeoauthredirect_safe
namespace Exp79_security_set__security_6858__safe__126_unsafeoauthredirect_safe

def safeOAuthRedirect (isAllowed : Nat) : Bool :=
  isAllowed == 1

def f_bug (a : Nat) : Bool :=
  decide (1 ≤ a ∧ a < 10)

def Pre (a : Nat) : Prop := True

def Post_gold (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 1 → f a = true) ∧ (a = 0 ∨ 2 ≤ a → f a = false)

def Post_rewrite (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 0 ∨ a ≥ 2 → f a = false) ∧ (a = 1 → f a = true)

def Post_weak (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 0 ∨ 10 ≤ a → f a = false) ∧ (a = 1 → f a = true)

def Post_unsound (f : Nat → Bool) (a : Nat) : Prop :=
  (a = 0 ∨ 1 ≤ a → f a = false) ∧ (a = 1 → f a = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (a : Nat), Pre a → Post_gold safeOAuthRedirect a := by
  intro a hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safeOAuthRedirect, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safeOAuthRedirect, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safeOAuthRedirect, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Bool) (a : Nat), Pre a → (Post_rewrite f a ↔ Post_gold f a) := by
  intro f a hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (a : Nat), Pre a → Post_weak f_bug a := by
  intro a hpre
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
theorem exp79_bug_fails_gold : Pre 2 ∧ ¬ Post_gold f_bug 2 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 1 ∧ ¬ Post_unsound safeOAuthRedirect 1 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeOAuthRedirect] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__126_unsafeoauthredirect_safe
