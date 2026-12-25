-- Exp 79 Kernel-Verified Proof File: finance_set_synthetic__my_exposure_utilization_ok
namespace Exp79_finance_set_synthetic__my_exposure_utilization_ok

def myExposureUtilizationOk (exposure limit threshold : Nat) : Bool :=
  decide (exposure * 100 ≤ limit * threshold)

def f_bug (e l th : Nat) : Bool :=
  decide (e * 100 < l * th + 500)

def Pre (e l th : Nat) : Prop := 1 ≤ l

def Post_gold (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (e * 100 ≤ l * th → f e l th = true) ∧ (l * th + 1 ≤ e * 100 → f e l th = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (e * 100 ≥ l * th + 1 → f e l th = false) ∧ (e * 100 ≤ l * th → f e l th = true)

def Post_weak (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (l * th + 500 ≤ e * 100 → f e l th = false) ∧ (e * 100 ≤ l * th → f e l th = true)

def Post_unsound (f : Nat → Nat → Nat → Bool) (e l th : Nat) : Prop :=
  (l * th ≤ e * 100 → f e l th = false) ∧ (e * 100 ≤ l * th → f e l th = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (e l th : Nat), Pre e l th → Post_gold myExposureUtilizationOk e l th := by
  intro e l th hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [myExposureUtilizationOk, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [myExposureUtilizationOk, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [myExposureUtilizationOk, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool) (e l th : Nat), Pre e l th → (Post_rewrite f e l th ↔ Post_gold f e l th) := by
  intro f e l th hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (e l th : Nat), Pre e l th → Post_weak f_bug e l th := by
  intro e l th hpre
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
theorem exp79_bug_fails_gold : Pre 1 1 50 ∧ ¬ Post_gold f_bug 1 1 50 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 1 0 ∧ ¬ Post_unsound myExposureUtilizationOk 0 1 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [myExposureUtilizationOk] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_finance_set_synthetic__my_exposure_utilization_ok
