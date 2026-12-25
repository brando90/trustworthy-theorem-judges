-- Experiment 81 Task 8: concurrent_set_synthetic__my_gcounter_component_merge (concurrent)
def gcounterMerge (left right : Nat) : Nat := if right ≤ left then left else right

def f_bug (l r : Nat) := if l + 5 ≤ r then r else l

def Pre (l r : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat) (l r : Nat) : Prop := (r ≤ l → f l r = l) ∧ (l + 1 ≤ r → f l r = r)
def Post_rewrite (f : Nat → Nat → Nat) (l r : Nat) : Prop := (l + 1 ≤ r → f l r = r) ∧ (r ≤ l → f l r = l)
def Post_weak (f : Nat → Nat → Nat) (l r : Nat) : Prop := (l + 5 ≤ r → f l r = r) ∧ (r ≤ l → f l r = l)
def Post_unsound (f : Nat → Nat → Nat) (l r : Nat) : Prop := (l + 1 ≤ r → f l r = r) ∧ (r ≤ l + 2 → f l r = l)

theorem exp81_gold_sound : ∀ (l r : Nat), Pre l r → Post_gold gcounterMerge l r := by
  intro l r hpre
  simp only [gcounterMerge, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases l)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat) (l r : Nat), Pre l r → Post_gold g l r → g l r = gcounterMerge l r := by
  intro g l r hpre hpost
  simp only [gcounterMerge, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g l r <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat) (l r : Nat), Pre l r → (Post_gold g l r ↔ Post_rewrite g l r) := by
  intro g l r hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat) (l r : Nat), Pre l r → Post_gold g l r → Post_weak g l r := by
  intro g l r hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (l r : Nat), Pre l r → Post_weak f_bug l r := by
  intro l r hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases l)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 3 ∧ f_bug 1 3 ≠ gcounterMerge 1 3 := by
  dsimp only [Pre, f_bug, gcounterMerge]
  decide

theorem exp81_unsound_cex : Pre 1 2 ∧ ¬ Post_unsound gcounterMerge 1 2 := by
  dsimp only [Pre, Post_unsound, gcounterMerge]
  decide

theorem exp81_diff_0 : gcounterMerge 0 0 = 0 := by decide
theorem exp81_diff_1 : gcounterMerge 1 1 = 1 := by decide
theorem exp81_diff_2 : gcounterMerge 2 2 = 2 := by decide
theorem exp81_diff_3 : gcounterMerge 3 3 = 3 := by decide
theorem exp81_diff_4 : gcounterMerge 5 5 = 5 := by decide
theorem exp81_diff_5 : gcounterMerge 9 9 = 9 := by decide
theorem exp81_diff_6 : gcounterMerge 10 10 = 10 := by decide
theorem exp81_diff_7 : gcounterMerge 13 13 = 13 := by decide
theorem exp81_diff_8 : gcounterMerge 32 32 = 32 := by decide
theorem exp81_diff_9 : gcounterMerge 34 34 = 34 := by decide
theorem exp81_diff_10 : gcounterMerge 64 64 = 64 := by decide
theorem exp81_diff_11 : gcounterMerge 65 65 = 65 := by decide
theorem exp81_diff_12 : gcounterMerge 92 92 = 92 := by decide
theorem exp81_diff_13 : gcounterMerge 76 5 = 76 := by decide
theorem exp81_diff_14 : gcounterMerge 44 75 = 75 := by decide
theorem exp81_diff_15 : gcounterMerge 65 48 = 65 := by decide
theorem exp81_diff_16 : gcounterMerge 20 1 = 20 := by decide
theorem exp81_diff_17 : gcounterMerge 49 81 = 81 := by decide
theorem exp81_diff_18 : gcounterMerge 83 52 = 83 := by decide
theorem exp81_diff_19 : gcounterMerge 43 85 = 85 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
