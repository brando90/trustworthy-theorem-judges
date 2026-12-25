-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__103_unsafeunsignedkeyrotation_safe
namespace Exp79_security_set__security_6858__safe__103_unsafeunsignedkeyrotation_safe

def rotationAccepted (_oldKey _newKey : Nat) (signed : Bool) : Bool :=
  signed

def f_bug (o _n : Nat) (s : Bool) : Bool :=
  s || decide (o < 5)

def Pre (o n : Nat) (s : Bool) : Prop := True

def Post_gold (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool) : Prop :=
  (s = true → f o n s = true) ∧ (s = false → f o n s = false)

def Post_rewrite (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool) : Prop :=
  (false = s → f o n s = false) ∧ (true = s → f o n s = true)

def Post_weak (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool) : Prop :=
  (s = false ∧ 5 ≤ o → f o n s = false) ∧ (s = true → f o n s = true)

def Post_unsound (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool) : Prop :=
  (s = false ∨ 0 ≤ o → f o n s = false) ∧ (s = true → f o n s = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (o n : Nat) (s : Bool), Pre o n s → Post_gold rotationAccepted o n s := by
  intro o n s hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [rotationAccepted, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool), Pre o n s → Post_gold f o n s → f o n s = rotationAccepted o n s := by
  intro f o n s hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [rotationAccepted, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f o n s <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f o n s <;> cases hgx : rotationAccepted o n s <;> simp [rotationAccepted, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool), Pre o n s → (Post_rewrite f o n s ↔ Post_gold f o n s) := by
  intro f o n s hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Bool → Bool) (o n : Nat) (s : Bool), Pre o n s → Post_gold f o n s → Post_weak f o n s := by
  intro f o n s hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (o n : Nat) (s : Bool), Pre o n s → Post_weak f_bug o n s := by
  intro o n s hpre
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
theorem exp79_bug_fails_gold : Pre 0 0 false ∧ ¬ Post_gold f_bug 0 0 false := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 true ∧ ¬ Post_unsound rotationAccepted 0 0 true := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [rotationAccepted] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__103_unsafeunsignedkeyrotation_safe
