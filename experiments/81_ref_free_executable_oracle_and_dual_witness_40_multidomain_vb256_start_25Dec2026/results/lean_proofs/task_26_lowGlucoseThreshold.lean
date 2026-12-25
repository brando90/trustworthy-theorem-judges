-- Experiment 81 Task 26: medical_oss_set_real__my_low_glucose_threshold (medical_oss)
def lowGlucoseThreshold (minBg : Nat) : Nat := (minBg + 40) / 2

def f_bug (b : Nat) := if b ≤ 100 || 120 ≤ b then (b + 40) / 2 else 0

def Pre (b : Nat) : Prop := 40 ≤ b ∧ b ≤ 400
def Post_gold (f : Nat → Nat) (b : Nat) : Prop := (b ≤ 100 → f b = (b + 40) / 2) ∧ (101 ≤ b → f b = (b + 40) / 2)
def Post_rewrite (f : Nat → Nat) (b : Nat) : Prop := (101 ≤ b → f b = (40 + b) / 2) ∧ (b ≤ 100 → f b = (40 + b) / 2)
def Post_weak (f : Nat → Nat) (b : Nat) : Prop := (120 ≤ b → f b = (b + 40) / 2) ∧ (b ≤ 100 → f b = (b + 40) / 2)
def Post_unsound (f : Nat → Nat) (b : Nat) : Prop := (101 ≤ b → f b = (b + 42) / 2) ∧ (b ≤ 100 → f b = (b + 40) / 2)

theorem exp81_gold_sound : ∀ (b : Nat), Pre b → Post_gold lowGlucoseThreshold b := by
  intro b hpre
  simp only [lowGlucoseThreshold, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases b)
    all_goals (try cases b)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat) (b : Nat), Pre b → Post_gold g b → g b = lowGlucoseThreshold b := by
  intro g b hpre hpost
  simp only [lowGlucoseThreshold, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g b <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat) (b : Nat), Pre b → (Post_gold g b ↔ Post_rewrite g b) := by
  intro g b hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat) (b : Nat), Pre b → Post_gold g b → Post_weak g b := by
  intro g b hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (b : Nat), Pre b → Post_weak f_bug b := by
  intro b hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases b)
    all_goals (try cases b)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 110 ∧ f_bug 110 ≠ lowGlucoseThreshold 110 := by
  dsimp only [Pre, f_bug, lowGlucoseThreshold]
  decide

theorem exp81_unsound_cex : Pre 101 ∧ ¬ Post_unsound lowGlucoseThreshold 101 := by
  dsimp only [Pre, Post_unsound, lowGlucoseThreshold]
  decide

theorem exp81_diff_0 : lowGlucoseThreshold 40 = 40 := by decide
theorem exp81_diff_1 : lowGlucoseThreshold 41 = 40 := by decide
theorem exp81_diff_2 : lowGlucoseThreshold 100 = 70 := by decide
theorem exp81_diff_3 : lowGlucoseThreshold 101 = 70 := by decide
theorem exp81_diff_4 : lowGlucoseThreshold 110 = 75 := by decide
theorem exp81_diff_5 : lowGlucoseThreshold 400 = 220 := by decide
theorem exp81_diff_6 : lowGlucoseThreshold 40 = 40 := by decide
theorem exp81_diff_7 : lowGlucoseThreshold 41 = 40 := by decide
theorem exp81_diff_8 : lowGlucoseThreshold 100 = 70 := by decide
theorem exp81_diff_9 : lowGlucoseThreshold 101 = 70 := by decide
theorem exp81_diff_10 : lowGlucoseThreshold 141 = 90 := by decide
theorem exp81_diff_11 : lowGlucoseThreshold 267 = 153 := by decide
theorem exp81_diff_12 : lowGlucoseThreshold 233 = 136 := by decide
theorem exp81_diff_13 : lowGlucoseThreshold 222 = 131 := by decide
theorem exp81_diff_14 : lowGlucoseThreshold 84 = 62 := by decide
theorem exp81_diff_15 : lowGlucoseThreshold 383 = 211 := by decide
theorem exp81_diff_16 : lowGlucoseThreshold 111 = 75 := by decide
theorem exp81_diff_17 : lowGlucoseThreshold 235 = 137 := by decide
theorem exp81_diff_18 : lowGlucoseThreshold 120 = 80 := by decide
theorem exp81_diff_19 : lowGlucoseThreshold 162 = 101 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
