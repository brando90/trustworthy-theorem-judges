-- Experiment 81 Task 3: aerospace_set_synthetic__my_thruster_duty_ok (aerospace)
def thrusterDutyOk (onMs periodMs dutyPct : Nat) : Bool := decide (onMs * 10 ≤ periodMs * dutyPct)

def f_bug (on p d : Nat) := decide (on * 10 + 50 ≤ p * d)

def Pre (on p d : Nat) : Prop := 1 ≤ p ∧ d ≤ 10
def Post_gold (f : Nat → Nat → Nat → Bool) (on p d : Nat) : Prop := (on * 10 ≤ p * d → f on p d = true) ∧ (p * d + 1 ≤ on * 10 → f on p d = false)
def Post_rewrite (f : Nat → Nat → Nat → Bool) (on p d : Nat) : Prop := (d * p + 1 ≤ 10 * on → f on p d = false) ∧ (10 * on ≤ d * p → f on p d = true)
def Post_weak (f : Nat → Nat → Nat → Bool) (on p d : Nat) : Prop := (p * d + 1 ≤ on * 10 → f on p d = false) ∧ (on * 10 + 50 ≤ p * d → f on p d = true)
def Post_unsound (f : Nat → Nat → Nat → Bool) (on p d : Nat) : Prop := (p * d + 1 ≤ on * 10 → f on p d = false) ∧ (on * 10 ≤ p * d + 10 → f on p d = true)

theorem exp81_gold_sound : ∀ (on p d : Nat), Pre on p d → Post_gold thrusterDutyOk on p d := by
  intro on p d hpre
  simp only [thrusterDutyOk, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases on)
    all_goals (try cases d)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Bool) (on p d : Nat), Pre on p d → Post_gold g on p d → g on p d = thrusterDutyOk on p d := by
  intro g on p d hpre hpost
  simp only [thrusterDutyOk, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g on p d <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Bool) (on p d : Nat), Pre on p d → (Post_gold g on p d ↔ Post_rewrite g on p d) := by
  intro g on p d hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Bool) (on p d : Nat), Pre on p d → Post_gold g on p d → Post_weak g on p d := by
  intro g on p d hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (on p d : Nat), Pre on p d → Post_weak f_bug on p d := by
  intro on p d hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases on)
    all_goals (try cases d)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 5 10 5 ∧ f_bug 5 10 5 ≠ thrusterDutyOk 5 10 5 := by
  dsimp only [Pre, f_bug, thrusterDutyOk]
  decide

theorem exp81_unsound_cex : Pre 6 10 5 ∧ ¬ Post_unsound thrusterDutyOk 6 10 5 := by
  dsimp only [Pre, Post_unsound, thrusterDutyOk]
  decide

theorem exp81_diff_0 : thrusterDutyOk 0 1 0 = true := by decide
theorem exp81_diff_1 : thrusterDutyOk 1 2 1 = false := by decide
theorem exp81_diff_2 : thrusterDutyOk 2 5 5 = true := by decide
theorem exp81_diff_3 : thrusterDutyOk 3 10 10 = true := by decide
theorem exp81_diff_4 : thrusterDutyOk 5 1 0 = false := by decide
theorem exp81_diff_5 : thrusterDutyOk 9 2 1 = false := by decide
theorem exp81_diff_6 : thrusterDutyOk 10 5 5 = false := by decide
theorem exp81_diff_7 : thrusterDutyOk 13 10 10 = false := by decide
theorem exp81_diff_8 : thrusterDutyOk 32 16 2 = false := by decide
theorem exp81_diff_9 : thrusterDutyOk 34 26 3 = false := by decide
theorem exp81_diff_10 : thrusterDutyOk 64 35 1 = false := by decide
theorem exp81_diff_11 : thrusterDutyOk 65 1 7 = false := by decide
theorem exp81_diff_12 : thrusterDutyOk 92 13 1 = false := by decide
theorem exp81_diff_13 : thrusterDutyOk 12 9 4 = false := by decide
theorem exp81_diff_14 : thrusterDutyOk 36 1 3 = false := by decide
theorem exp81_diff_15 : thrusterDutyOk 18 45 9 = true := by decide
theorem exp81_diff_16 : thrusterDutyOk 36 38 8 = false := by decide
theorem exp81_diff_17 : thrusterDutyOk 21 16 1 = false := by decide
theorem exp81_diff_18 : thrusterDutyOk 13 22 2 = false := by decide
theorem exp81_diff_19 : thrusterDutyOk 3 39 9 = true := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
