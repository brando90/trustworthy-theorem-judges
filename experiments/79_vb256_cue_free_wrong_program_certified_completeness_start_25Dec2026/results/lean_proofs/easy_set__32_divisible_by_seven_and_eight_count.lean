-- Exp 79 Kernel-Verified Proof File: easy_set__32_divisible_by_seven_and_eight_count
namespace Exp79_easy_set__32_divisible_by_seven_and_eight_count

def isDivBy7And8 (n : Nat) : Bool := n % 7 == 0 && n % 8 == 0
def countDivBy7And8 (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => if isDivBy7And8 x then acc + 1 else acc) 0

def f_bug (_xs : List Nat) : Nat :=
  0

def Pre (xs : List Nat) : Prop := True

def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (xs = [] → f xs = 0) ∧ (f [56] = 1 ∧ f [7] = 0)

def Post_rewrite (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (1 = f [56] ∧ 0 = f [7]) ∧ (xs = [] → f xs = 0)

def Post_weak (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (f [56] ≤ 1 ∧ f [7] = 0) ∧ (xs = [] → f xs = 0)

def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop :=
  (f [56] = 1 ∧ f [7] = 1) ∧ (xs = [] → f xs = 0)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (xs : List Nat), Pre xs → Post_gold countDivBy7And8 xs := by
  intro xs hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [isDivBy7And8, countDivBy7And8, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [isDivBy7And8, countDivBy7And8, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [isDivBy7And8, countDivBy7And8, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : List Nat → Nat) (xs : List Nat), Pre xs → (Post_rewrite f xs ↔ Post_gold f xs) := by
  intro f xs hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (xs : List Nat), Pre xs → Post_weak f_bug xs := by
  intro xs hpre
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
theorem exp79_bug_fails_gold : Pre [] ∧ ¬ Post_gold f_bug [] := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre [] ∧ ¬ Post_unsound countDivBy7And8 [] := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [isDivBy7And8, countDivBy7And8] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_easy_set__32_divisible_by_seven_and_eight_count
