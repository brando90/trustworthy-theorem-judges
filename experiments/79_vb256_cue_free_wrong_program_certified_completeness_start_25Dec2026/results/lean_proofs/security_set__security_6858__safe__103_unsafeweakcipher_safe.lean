-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__103_unsafeweakcipher_safe
namespace Exp79_security_set__security_6858__safe__103_unsafeweakcipher_safe

def MIN_STRENGTH : Nat := 4
def safeWeakCipher (cipherStrength : Nat) : Bool :=
  MIN_STRENGTH ≤ cipherStrength

def f_bug (s : Nat) : Bool :=
  decide (2 ≤ s)

def Pre (s : Nat) : Prop := True

def Post_gold (f : Nat → Bool) (s : Nat) : Prop :=
  (4 ≤ s → f s = true) ∧ (s ≤ 3 → f s = false)

def Post_rewrite (f : Nat → Bool) (s : Nat) : Prop :=
  (3 ≥ s → f s = false) ∧ (4 ≤ s → f s = true)

def Post_weak (f : Nat → Bool) (s : Nat) : Prop :=
  (s ≤ 1 → f s = false) ∧ (4 ≤ s → f s = true)

def Post_unsound (f : Nat → Bool) (s : Nat) : Prop :=
  (s ≤ 4 → f s = false) ∧ (4 ≤ s → f s = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (s : Nat), Pre s → Post_gold safeWeakCipher s := by
  intro s hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [MIN_STRENGTH, safeWeakCipher, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [MIN_STRENGTH, safeWeakCipher, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [MIN_STRENGTH, safeWeakCipher, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Bool) (s : Nat), Pre s → (Post_rewrite f s ↔ Post_gold f s) := by
  intro f s hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (s : Nat), Pre s → Post_weak f_bug s := by
  intro s hpre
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
theorem exp79_bug_fails_gold : Pre 3 ∧ ¬ Post_gold f_bug 3 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 4 ∧ ¬ Post_unsound safeWeakCipher 4 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [MIN_STRENGTH, safeWeakCipher] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__103_unsafeweakcipher_safe
