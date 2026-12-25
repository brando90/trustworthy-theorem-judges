-- Exp 79 Kernel-Verified Proof File: humaneval_set__humaneval_29_filter_by_prefix
namespace Exp79_humaneval_set__humaneval_29_filter_by_prefix

def filter_by_prefix (xs : List String) (p : String) : List String :=
  xs.filter (fun s => String.startsWith s p)

def f_bug (_xs : List String) (_p : String) : List String :=
  []

def Pre (xs : List String) (p : String) : Prop := True

def Post_gold (f : List String → String → List String) (xs : List String) (p : String) : Prop :=
  (xs = [] → f xs p = []) ∧ ((f ["abc"] "a").length = 1 ∧ (f ["bcd"] "a").length = 0)

def Post_rewrite (f : List String → String → List String) (xs : List String) (p : String) : Prop :=
  (0 = (f ["bcd"] "a").length ∧ 1 = (f ["abc"] "a").length) ∧ ([] = xs → [] = f xs p)

def Post_weak (f : List String → String → List String) (xs : List String) (p : String) : Prop :=
  (xs = [] → f xs p = []) ∧ ((f ["abc"] "a").length ≤ 1 ∧ (f ["bcd"] "a").length = 0)

def Post_unsound (f : List String → String → List String) (xs : List String) (p : String) : Prop :=
  (xs = [] → f xs p = []) ∧ ((f ["abc"] "a").length = 1 ∧ (f ["bcd"] "a").length = 1)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (xs : List String) (p : String), Pre xs p → Post_gold filter_by_prefix xs p := by
  intro xs p hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [filter_by_prefix, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [filter_by_prefix, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try constructor
    all_goals try (simp [filter_by_prefix, String.length_append, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *; try omega; try decide; try rfl)
    all_goals try omega
    all_goals try decide
    all_goals try rfl

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : List String → String → List String) (xs : List String) (p : String), Pre xs p → (Post_rewrite f xs p ↔ Post_gold f xs p) := by
  intro f xs p hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (xs : List String) (p : String), Pre xs p → Post_weak f_bug xs p := by
  intro xs p hpre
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
theorem exp79_bug_fails_gold : Pre [] "" ∧ ¬ Post_gold f_bug [] "" := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre [] "" ∧ ¬ Post_unsound filter_by_prefix [] "" := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [filter_by_prefix] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_humaneval_set__humaneval_29_filter_by_prefix
