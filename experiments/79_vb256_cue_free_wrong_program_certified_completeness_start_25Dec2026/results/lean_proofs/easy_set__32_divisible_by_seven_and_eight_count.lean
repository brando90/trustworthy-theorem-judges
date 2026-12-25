-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): easy_set__32_divisible_by_seven_and_eight_count
namespace Exp79_easy_set__32_divisible_by_seven_and_eight_count

def isDivBy7And8 (n : Nat) : Bool := n % 7 == 0 && n % 8 == 0
def countDivBy7And8 (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => if isDivBy7And8 x then acc + 1 else acc) 0

def f_bug (xs : List Nat) : Nat :=
  countDivBy7And8 xs + 1

def Pre (xs : List Nat) : Prop := True

def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (countDivBy7And8 xs ≤ f xs) ∧ (f xs ≤ countDivBy7And8 xs)

def Post_rewrite (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (f xs ≤ countDivBy7And8 xs + 0) ∧ (0 + countDivBy7And8 xs ≤ f xs)

def Post_weak (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (f xs ≤ countDivBy7And8 xs + 3) ∧ (countDivBy7And8 xs ≤ f xs)

def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (f xs ≤ countDivBy7And8 xs + 1) ∧ (countDivBy7And8 xs + 1 ≤ f xs)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (xs : List Nat), Pre xs → Post_gold countDivBy7And8 xs := by
  intro xs hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [isDivBy7And8, countDivBy7And8, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : List Nat → Nat) (xs : List Nat), Pre xs → Post_gold f xs → f xs = countDivBy7And8 xs := by
  intro f xs hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [isDivBy7And8, countDivBy7And8, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f xs <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f xs <;> cases hgx : countDivBy7And8 xs <;> simp [isDivBy7And8, countDivBy7And8, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : List Nat → Nat) (xs : List Nat), Pre xs → (Post_rewrite f xs ↔ Post_gold f xs) := by
  intro f xs hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : List Nat → Nat) (xs : List Nat), Pre xs → Post_gold f xs → Post_weak f xs := by
  intro f xs hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (xs : List Nat), Pre xs → Post_weak f_bug xs := by
  intro xs hpre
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
theorem exp79_bug_fails_gold : Pre [] ∧ ¬ Post_gold f_bug [] := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre [] ∧ ¬ Post_unsound countDivBy7And8 [] := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [isDivBy7And8, countDivBy7And8] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_easy_set__32_divisible_by_seven_and_eight_count
