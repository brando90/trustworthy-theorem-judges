-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__38_unsafetofukey_safe
namespace Exp79_security_set__security_6858__safe__38_unsafetofukey_safe

def safeTofuKey (firstSeen newKey storedKey : Nat) : Bool :=
  if firstSeen == 1 then true else newKey == storedKey

def f_bug (_fs nk sk : Nat) : Bool :=
  decide (nk < sk + 5 ∧ sk < nk + 5)

def Pre (fs nk sk : Nat) : Prop := fs = 0

def Post_gold (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat) : Prop :=
  (nk = sk → f fs nk sk = true) ∧ (nk + 1 ≤ sk ∨ sk + 1 ≤ nk → f fs nk sk = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat) : Prop :=
  (sk + 1 ≤ nk ∨ nk + 1 ≤ sk → f fs nk sk = false) ∧ (sk = nk → f fs nk sk = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat) : Prop :=
  (nk + 5 ≤ sk ∨ sk + 5 ≤ nk → f fs nk sk = false) ∧ (nk = sk → f fs nk sk = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat) : Prop :=
  (nk + 0 ≤ sk ∨ sk + 1 ≤ nk → f fs nk sk = false) ∧ (nk = sk → f fs nk sk = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (fs nk sk : Nat), Pre fs nk sk → Post_gold safeTofuKey fs nk sk := by
  intro fs nk sk hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeTofuKey, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat), Pre fs nk sk → Post_gold f fs nk sk → f fs nk sk = safeTofuKey fs nk sk := by
  intro f fs nk sk hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeTofuKey, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f fs nk sk <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f fs nk sk <;> cases hgx : safeTofuKey fs nk sk <;> simp [safeTofuKey, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat), Pre fs nk sk → (Post_rewrite f fs nk sk ↔ Post_gold f fs nk sk) := by
  intro f fs nk sk hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Bool) (fs nk sk : Nat), Pre fs nk sk → Post_gold f fs nk sk → Post_weak f fs nk sk := by
  intro f fs nk sk hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (fs nk sk : Nat), Pre fs nk sk → Post_weak f_bug fs nk sk := by
  intro fs nk sk hpre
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
theorem exp79_bug_fails_gold : Pre 0 0 1 ∧ ¬ Post_gold f_bug 0 0 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 0 ∧ ¬ Post_unsound safeTofuKey 0 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeTofuKey] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__38_unsafetofukey_safe
