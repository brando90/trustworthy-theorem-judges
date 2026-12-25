-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__105_unsafephishingvalidcert_safe
namespace Exp79_security_set__security_6858__safe__105_unsafephishingvalidcert_safe

def safePhishingCertCheck (intendedTarget urlHost certHost : Nat) : Bool :=
  certHost == urlHost && urlHost == intendedTarget

def f_bug (i u c : Nat) : Bool :=
  decide (c ≤ u + 5 ∧ u ≤ c + 5 ∧ u ≤ i + 5 ∧ i ≤ u + 5)

def Pre (i u c : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (c = u ∧ u = i → f i u c = true) ∧ (c < u ∨ u < c ∨ u < i ∨ i < u → f i u c = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (u > c ∨ c > u ∨ i > u ∨ u > i → f i u c = false) ∧ (c = u ∧ u = i → f i u c = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (c + 5 < u ∨ u + 5 < c ∨ u + 5 < i ∨ i + 5 < u → f i u c = false) ∧ (c = u ∧ u = i → f i u c = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (c ≤ u ∨ u < c ∨ u < i ∨ i < u → f i u c = false) ∧ (c = u ∧ u = i → f i u c = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (i u c : Nat), Pre i u c → Post_gold safePhishingCertCheck i u c := by
  intro i u c hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safePhishingCertCheck, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safePhishingCertCheck, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safePhishingCertCheck, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (i u c : Nat), Pre i u c → (Post_rewrite f i u c ↔ Post_gold f i u c) := by
  intro f i u c hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (i u c : Nat), Pre i u c → Post_weak f_bug i u c := by
  intro i u c hpre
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
theorem exp79_bug_fails_gold : Pre 0 1 1 ∧ ¬ Post_gold f_bug 0 1 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 0 ∧ ¬ Post_unsound safePhishingCertCheck 0 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safePhishingCertCheck] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__105_unsafephishingvalidcert_safe
