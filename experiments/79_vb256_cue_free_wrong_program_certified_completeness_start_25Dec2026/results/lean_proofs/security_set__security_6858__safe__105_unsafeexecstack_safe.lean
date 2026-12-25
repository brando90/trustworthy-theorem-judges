-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__105_unsafeexecstack_safe
namespace Exp79_security_set__security_6858__safe__105_unsafeexecstack_safe

def safeExecStack (addr stackStart stackEnd : Nat) : Bool :=
  !(stackStart ≤ addr && addr < stackEnd)

def f_bug (a s e : Nat) : Bool :=
  !(decide (s + 5 ≤ a ∧ a + 5 < e))

def Pre (a s e : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (a < s ∨ e ≤ a → f a s e = true) ∧ (s ≤ a ∧ a < e → f a s e = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (a ≥ s ∧ e > a → f a s e = false) ∧ (a < s ∨ e ≤ a → f a s e = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (s + 5 ≤ a ∧ a + 5 < e → f a s e = false) ∧ (a < s ∨ e ≤ a → f a s e = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (s ≤ a ∧ a ≤ e → f a s e = false) ∧ (a < s ∨ e ≤ a → f a s e = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (a s e : Nat), Pre a s e → Post_gold safeExecStack a s e := by
  intro a s e hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safeExecStack, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safeExecStack, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safeExecStack, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (a s e : Nat), Pre a s e → (Post_rewrite f a s e ↔ Post_gold f a s e) := by
  intro f a s e hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (a s e : Nat), Pre a s e → Post_weak f_bug a s e := by
  intro a s e hpre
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
theorem exp79_bug_fails_gold : Pre 1 1 5 ∧ ¬ Post_gold f_bug 1 1 5 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 5 1 5 ∧ ¬ Post_unsound safeExecStack 5 1 5 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeExecStack] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__105_unsafeexecstack_safe
