-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): finance_set_synthetic__my_exposure_utilization_ok
namespace Exp79_finance_set_synthetic__my_exposure_utilization_ok

def myExposureUtilizationOk (exposure limit threshold : Nat) : Bool :=
  decide (exposure * 100 ≤ limit * threshold)

def f_bug (e l th : Nat) : Bool :=
  decide (e * 100 < l * th + 500)

def Pre (e l th : Nat) : Prop := 1 ≤ l

def Post_gold (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (e * 100 ≤ l * th → f e l th = true) ∧ (l * th + 1 ≤ e * 100 → f e l th = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (1 + th * l ≤ 100 * e → f e l th = false) ∧ (100 * e ≤ th * l → f e l th = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (l * th + 500 ≤ e * 100 → f e l th = false) ∧ (e * 100 ≤ l * th → f e l th = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (l * th + 0 ≤ e * 100 → f e l th = false) ∧ (e * 100 ≤ l * th → f e l th = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (e l th : Nat), Pre e l th → Post_gold myExposureUtilizationOk e l th := by
  intro e l th hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [myExposureUtilizationOk, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Bool) (e l th : Nat), Pre e l th → Post_gold f e l th → f e l th = myExposureUtilizationOk e l th := by
  intro f e l th hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [myExposureUtilizationOk, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f e l th <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f e l th <;> cases hgx : myExposureUtilizationOk e l th <;> simp [myExposureUtilizationOk, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (e l th : Nat), Pre e l th → (Post_rewrite f e l th ↔ Post_gold f e l th) := by
  intro f e l th hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Bool) (e l th : Nat), Pre e l th → Post_gold f e l th → Post_weak f e l th := by
  intro f e l th hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (e l th : Nat), Pre e l th → Post_weak f_bug e l th := by
  intro e l th hpre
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
theorem exp79_bug_fails_gold : Pre 1 1 50 ∧ ¬ Post_gold f_bug 1 1 50 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 1 0 ∧ ¬ Post_unsound myExposureUtilizationOk 0 1 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [myExposureUtilizationOk] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_finance_set_synthetic__my_exposure_utilization_ok
