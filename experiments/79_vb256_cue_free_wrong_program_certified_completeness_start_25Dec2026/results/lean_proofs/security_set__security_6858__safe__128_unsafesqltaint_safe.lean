-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__128_unsafesqltaint_safe
namespace Exp79_security_set__security_6858__safe__128_unsafesqltaint_safe

def safeSQLTaint (tainted : Nat) : Bool :=
  tainted == 0

def f_bug (t : Nat) : Bool :=
  decide (t < 4)

def Pre (t : Nat) : Prop := True

def Post_gold (f : Nat → Bool) (t : Nat) : Prop :=
  (t = 0 → f t = true) ∧ (1 ≤ t → f t = false)

def Post_rewrite (f : Nat → Bool) (t : Nat) : Prop :=
  (0 + 1 ≤ t → f t = false) ∧ (0 = t → f t = true)

def Post_weak (f : Nat → Bool) (t : Nat) : Prop :=
  (4 ≤ t → f t = false) ∧ (t = 0 → f t = true)

def Post_unsound (f : Nat → Bool) (t : Nat) : Prop :=
  (0 ≤ t → f t = false) ∧ (t = 0 → f t = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (t : Nat), Pre t → Post_gold safeSQLTaint t := by
  intro t hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeSQLTaint, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Bool) (t : Nat), Pre t → Post_gold f t → f t = safeSQLTaint t := by
  intro f t hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeSQLTaint, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f t <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f t <;> cases hgx : safeSQLTaint t <;> simp [safeSQLTaint, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Bool) (t : Nat), Pre t → (Post_rewrite f t ↔ Post_gold f t) := by
  intro f t hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Bool) (t : Nat), Pre t → Post_gold f t → Post_weak f t := by
  intro f t hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (t : Nat), Pre t → Post_weak f_bug t := by
  intro t hpre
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
theorem exp79_bug_fails_gold : Pre 1 ∧ ¬ Post_gold f_bug 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 ∧ ¬ Post_unsound safeSQLTaint 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeSQLTaint] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__128_unsafesqltaint_safe
