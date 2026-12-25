-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__105_unsafephishingvalidcert_safe
namespace Exp79_security_set__security_6858__safe__105_unsafephishingvalidcert_safe

def safePhishingCertCheck (intendedTarget urlHost certHost : Nat) : Bool :=
  certHost == urlHost && urlHost == intendedTarget

def f_bug (i u c : Nat) : Bool :=
  decide (c ≤ u + 5 ∧ u ≤ c + 5 ∧ u ≤ i + 5 ∧ i ≤ u + 5)

def Pre (i u c : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (c = u ∧ u = i → f i u c = true) ∧ (c < u ∨ u < c ∨ u < i ∨ i < u → f i u c = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (i < u ∨ u < i ∨ u < c ∨ c < u → f i u c = false) ∧ (u = i ∧ c = u → f i u c = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (c + 5 < u ∨ u + 5 < c ∨ u + 5 < i ∨ i + 5 < u → f i u c = false) ∧ (c = u ∧ u = i → f i u c = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (i u c : Nat) : Prop :=
  (c ≤ u ∨ u < c ∨ u < i ∨ i < u → f i u c = false) ∧ (c = u ∧ u = i → f i u c = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (i u c : Nat), Pre i u c → Post_gold safePhishingCertCheck i u c := by
  intro i u c hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safePhishingCertCheck, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Bool) (i u c : Nat), Pre i u c → Post_gold f i u c → f i u c = safePhishingCertCheck i u c := by
  intro f i u c hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safePhishingCertCheck, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f i u c <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f i u c <;> cases hgx : safePhishingCertCheck i u c <;> simp [safePhishingCertCheck, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (i u c : Nat), Pre i u c → (Post_rewrite f i u c ↔ Post_gold f i u c) := by
  intro f i u c hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Bool) (i u c : Nat), Pre i u c → Post_gold f i u c → Post_weak f i u c := by
  intro f i u c hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (i u c : Nat), Pre i u c → Post_weak f_bug i u c := by
  intro i u c hpre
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
theorem exp79_bug_fails_gold : Pre 0 1 1 ∧ ¬ Post_gold f_bug 0 1 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 0 ∧ ¬ Post_unsound safePhishingCertCheck 0 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safePhishingCertCheck] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__105_unsafephishingvalidcert_safe
