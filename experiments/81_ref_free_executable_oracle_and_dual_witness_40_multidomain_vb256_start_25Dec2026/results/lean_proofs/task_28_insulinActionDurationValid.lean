-- Experiment 81 Task 28: medical_oss_set_synthetic__my_insulin_action_duration_valid (medical_oss)
def insulinActionDurationValid (hours : Nat) : Bool := decide (3 ≤ hours ∧ hours ≤ 8)

def f_bug (h : Nat) := decide (5 ≤ h ∧ h ≤ 8)

def Pre (h : Nat) : Prop := True
def Post_gold (f : Nat → Bool) (h : Nat) : Prop := (3 ≤ h ∧ h ≤ 8 → f h = true) ∧ (h ≤ 2 ∨ 9 ≤ h → f h = false)
def Post_rewrite (f : Nat → Bool) (h : Nat) : Prop := (9 ≤ h ∨ h ≤ 2 → f h = false) ∧ (h ≤ 8 ∧ 3 ≤ h → f h = true)
def Post_weak (f : Nat → Bool) (h : Nat) : Prop := (9 ≤ h ∨ h ≤ 2 → f h = false) ∧ (5 ≤ h ∧ h ≤ 8 → f h = true)
def Post_unsound (f : Nat → Bool) (h : Nat) : Prop := (9 ≤ h ∨ h ≤ 2 → f h = false) ∧ (2 ≤ h ∧ h ≤ 8 → f h = true)

theorem exp81_gold_sound : ∀ (h : Nat), Pre h → Post_gold insulinActionDurationValid h := by
  intro h hpre
  simp only [insulinActionDurationValid, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases h)
    all_goals (try cases h)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Bool) (h : Nat), Pre h → Post_gold g h → g h = insulinActionDurationValid h := by
  intro g h hpre hpost
  simp only [insulinActionDurationValid, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g h <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Bool) (h : Nat), Pre h → (Post_gold g h ↔ Post_rewrite g h) := by
  intro g h hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Bool) (h : Nat), Pre h → Post_gold g h → Post_weak g h := by
  intro g h hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (h : Nat), Pre h → Post_weak f_bug h := by
  intro h hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases h)
    all_goals (try cases h)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 4 ∧ f_bug 4 ≠ insulinActionDurationValid 4 := by
  dsimp only [Pre, f_bug, insulinActionDurationValid]
  decide

theorem exp81_unsound_cex : Pre 2 ∧ ¬ Post_unsound insulinActionDurationValid 2 := by
  dsimp only [Pre, Post_unsound, insulinActionDurationValid]
  decide

theorem exp81_diff_0 : insulinActionDurationValid 0 = false := by decide
theorem exp81_diff_1 : insulinActionDurationValid 1 = false := by decide
theorem exp81_diff_2 : insulinActionDurationValid 2 = false := by decide
theorem exp81_diff_3 : insulinActionDurationValid 3 = true := by decide
theorem exp81_diff_4 : insulinActionDurationValid 5 = true := by decide
theorem exp81_diff_5 : insulinActionDurationValid 9 = false := by decide
theorem exp81_diff_6 : insulinActionDurationValid 10 = false := by decide
theorem exp81_diff_7 : insulinActionDurationValid 13 = false := by decide
theorem exp81_diff_8 : insulinActionDurationValid 32 = false := by decide
theorem exp81_diff_9 : insulinActionDurationValid 34 = false := by decide
theorem exp81_diff_10 : insulinActionDurationValid 64 = false := by decide
theorem exp81_diff_11 : insulinActionDurationValid 65 = false := by decide
theorem exp81_diff_12 : insulinActionDurationValid 92 = false := by decide
theorem exp81_diff_13 : insulinActionDurationValid 59 = false := by decide
theorem exp81_diff_14 : insulinActionDurationValid 89 = false := by decide
theorem exp81_diff_15 : insulinActionDurationValid 55 = false := by decide
theorem exp81_diff_16 : insulinActionDurationValid 86 = false := by decide
theorem exp81_diff_17 : insulinActionDurationValid 48 = false := by decide
theorem exp81_diff_18 : insulinActionDurationValid 30 = false := by decide
theorem exp81_diff_19 : insulinActionDurationValid 52 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
