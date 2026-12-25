-- Experiment 81 Task 7: concurrent_set_synthetic__my_or_set_visible (concurrent)
def orSetVisible (added removed : Bool) : Bool := added && (!removed)

def f_bug (a r : Bool) := a || (!r)

def Pre (a r : Bool) : Prop := True
def Post_gold (f : Bool → Bool → Bool) (a r : Bool) : Prop := (a = true ∧ r = false → f a r = true) ∧ (a = false ∨ r = true → f a r = false)
def Post_rewrite (f : Bool → Bool → Bool) (a r : Bool) : Prop := (r = true ∨ a = false → f a r = false) ∧ (r = false ∧ a = true → f a r = true)
def Post_weak (f : Bool → Bool → Bool) (a r : Bool) : Prop := (a = false ∧ r = true → f a r = false) ∧ (a = true ∧ r = false → f a r = true)
def Post_unsound (f : Bool → Bool → Bool) (a r : Bool) : Prop := (r = true ∨ a = false → f a r = false) ∧ (a = true ∨ r = false → f a r = true)

theorem exp81_gold_sound : ∀ (a r : Bool), Pre a r → Post_gold orSetVisible a r := by
  intro a r hpre
  simp only [orSetVisible, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Bool → Bool → Bool) (a r : Bool), Pre a r → Post_gold g a r → g a r = orSetVisible a r := by
  intro g a r hpre hpost
  simp only [orSetVisible, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g a r <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Bool → Bool → Bool) (a r : Bool), Pre a r → (Post_gold g a r ↔ Post_rewrite g a r) := by
  intro g a r hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Bool → Bool → Bool) (a r : Bool), Pre a r → Post_gold g a r → Post_weak g a r := by
  intro g a r hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (a r : Bool), Pre a r → Post_weak f_bug a r := by
  intro a r hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre true true ∧ f_bug true true ≠ orSetVisible true true := by
  dsimp only [Pre, f_bug, orSetVisible]
  decide

theorem exp81_unsound_cex : Pre true true ∧ ¬ Post_unsound orSetVisible true true := by
  dsimp only [Pre, Post_unsound, orSetVisible]
  decide

theorem exp81_diff_0 : orSetVisible false true = false := by decide
theorem exp81_diff_1 : orSetVisible true false = true := by decide
theorem exp81_diff_2 : orSetVisible false true = false := by decide
theorem exp81_diff_3 : orSetVisible true false = true := by decide
theorem exp81_diff_4 : orSetVisible false true = false := by decide
theorem exp81_diff_5 : orSetVisible true false = true := by decide
theorem exp81_diff_6 : orSetVisible false true = false := by decide
theorem exp81_diff_7 : orSetVisible true false = true := by decide
theorem exp81_diff_8 : orSetVisible false true = false := by decide
theorem exp81_diff_9 : orSetVisible false true = false := by decide
theorem exp81_diff_10 : orSetVisible false true = false := by decide
theorem exp81_diff_11 : orSetVisible false false = false := by decide
theorem exp81_diff_12 : orSetVisible true true = false := by decide
theorem exp81_diff_13 : orSetVisible false true = false := by decide
theorem exp81_diff_14 : orSetVisible true false = true := by decide
theorem exp81_diff_15 : orSetVisible true false = true := by decide
theorem exp81_diff_16 : orSetVisible false false = false := by decide
theorem exp81_diff_17 : orSetVisible false true = false := by decide
theorem exp81_diff_18 : orSetVisible true true = false := by decide
theorem exp81_diff_19 : orSetVisible true true = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
