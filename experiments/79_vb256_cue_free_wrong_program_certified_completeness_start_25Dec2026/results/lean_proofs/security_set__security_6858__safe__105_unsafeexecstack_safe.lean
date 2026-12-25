-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__105_unsafeexecstack_safe
namespace Exp79_security_set__security_6858__safe__105_unsafeexecstack_safe

def safeExecStack (addr stackStart stackEnd : Nat) : Bool :=
  !(stackStart ≤ addr && addr < stackEnd)

def f_bug (a s e : Nat) : Bool :=
  !(decide (s + 5 ≤ a ∧ a + 5 < e))

def Pre (a s e : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (a < s ∨ e ≤ a → f a s e = true) ∧ (s ≤ a ∧ a < e → f a s e = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (a < e ∧ s ≤ a → f a s e = false) ∧ (e ≤ a ∨ a < s → f a s e = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (s + 5 ≤ a ∧ a + 5 < e → f a s e = false) ∧ (a < s ∨ e ≤ a → f a s e = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (a s e : Nat) : Prop :=
  (s ≤ a ∧ a ≤ e → f a s e = false) ∧ (a < s ∨ e ≤ a → f a s e = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (a s e : Nat), Pre a s e → Post_gold safeExecStack a s e := by
  intro a s e hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeExecStack, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Bool) (a s e : Nat), Pre a s e → Post_gold f a s e → f a s e = safeExecStack a s e := by
  intro f a s e hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeExecStack, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f a s e <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f a s e <;> cases hgx : safeExecStack a s e <;> simp [safeExecStack, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (a s e : Nat), Pre a s e → (Post_rewrite f a s e ↔ Post_gold f a s e) := by
  intro f a s e hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Bool) (a s e : Nat), Pre a s e → Post_gold f a s e → Post_weak f a s e := by
  intro f a s e hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (a s e : Nat), Pre a s e → Post_weak f_bug a s e := by
  intro a s e hpre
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
theorem exp79_bug_fails_gold : Pre 1 1 5 ∧ ¬ Post_gold f_bug 1 1 5 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 5 1 5 ∧ ¬ Post_unsound safeExecStack 5 1 5 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeExecStack] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__105_unsafeexecstack_safe
