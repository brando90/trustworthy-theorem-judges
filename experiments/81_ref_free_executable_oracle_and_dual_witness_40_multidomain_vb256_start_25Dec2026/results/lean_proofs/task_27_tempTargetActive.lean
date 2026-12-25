-- Experiment 81 Task 27: medical_oss_set_real__my_temp_target_active (medical_oss)
def tempTargetActive (ageMin durMin : Nat) (cancel : Bool) : Bool := (!cancel) && decide (1 ≤ durMin ∧ ageMin + 1 ≤ durMin)

def f_bug (a d : Nat) (c : Bool) := (!c) && decide (1 ≤ d ∧ a + 5 ≤ d)

def Pre (a d : Nat) (c : Bool) : Prop := True
def Post_gold (f : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool) : Prop := (c = false ∧ 1 ≤ d ∧ a + 1 ≤ d → f a d c = true) ∧ (c = true ∨ d = 0 ∨ d ≤ a → f a d c = false)
def Post_rewrite (f : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool) : Prop := (d ≤ a ∨ d = 0 ∨ c = true → f a d c = false) ∧ (a + 1 ≤ d ∧ 1 ≤ d ∧ c = false → f a d c = true)
def Post_weak (f : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool) : Prop := (d ≤ a ∨ d = 0 ∨ c = true → f a d c = false) ∧ (c = false ∧ 1 ≤ d ∧ a + 5 ≤ d → f a d c = true)
def Post_unsound (f : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool) : Prop := (d ≤ a ∨ d = 0 ∨ c = true → f a d c = false) ∧ (c = false ∧ 1 ≤ d ∧ a ≤ d → f a d c = true)

theorem exp81_gold_sound : ∀ (a d : Nat) (c : Bool), Pre a d c → Post_gold tempTargetActive a d c := by
  intro a d c hpre
  simp only [tempTargetActive, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool), Pre a d c → Post_gold g a d c → g a d c = tempTargetActive a d c := by
  intro g a d c hpre hpost
  simp only [tempTargetActive, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g a d c <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool), Pre a d c → (Post_gold g a d c ↔ Post_rewrite g a d c) := by
  intro g a d c hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool → Bool) (a d : Nat) (c : Bool), Pre a d c → Post_gold g a d c → Post_weak g a d c := by
  intro g a d c hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (a d : Nat) (c : Bool), Pre a d c → Post_weak f_bug a d c := by
  intro a d c hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 3 false ∧ f_bug 1 3 false ≠ tempTargetActive 1 3 false := by
  dsimp only [Pre, f_bug, tempTargetActive]
  decide

theorem exp81_unsound_cex : Pre 3 3 false ∧ ¬ Post_unsound tempTargetActive 3 3 false := by
  dsimp only [Pre, Post_unsound, tempTargetActive]
  decide

theorem exp81_diff_0 : tempTargetActive 0 0 false = false := by decide
theorem exp81_diff_1 : tempTargetActive 1 1 true = false := by decide
theorem exp81_diff_2 : tempTargetActive 2 2 false = false := by decide
theorem exp81_diff_3 : tempTargetActive 3 3 true = false := by decide
theorem exp81_diff_4 : tempTargetActive 5 5 false = false := by decide
theorem exp81_diff_5 : tempTargetActive 9 9 true = false := by decide
theorem exp81_diff_6 : tempTargetActive 10 10 false = false := by decide
theorem exp81_diff_7 : tempTargetActive 13 13 true = false := by decide
theorem exp81_diff_8 : tempTargetActive 32 32 false = false := by decide
theorem exp81_diff_9 : tempTargetActive 34 34 true = false := by decide
theorem exp81_diff_10 : tempTargetActive 64 64 true = false := by decide
theorem exp81_diff_11 : tempTargetActive 65 65 false = false := by decide
theorem exp81_diff_12 : tempTargetActive 92 92 true = false := by decide
theorem exp81_diff_13 : tempTargetActive 94 63 false = false := by decide
theorem exp81_diff_14 : tempTargetActive 94 66 true = false := by decide
theorem exp81_diff_15 : tempTargetActive 43 63 true = false := by decide
theorem exp81_diff_16 : tempTargetActive 56 99 false = true := by decide
theorem exp81_diff_17 : tempTargetActive 26 34 false = true := by decide
theorem exp81_diff_18 : tempTargetActive 50 75 false = true := by decide
theorem exp81_diff_19 : tempTargetActive 24 71 false = true := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
