-- Experiment 81 Task 22: hardware_set_synthetic__my_sync_reset_zero (hardware)
def syncResetZero (reset : Bool) (nextState : Nat) : Nat := if reset then 0 else nextState

def f_bug (r : Bool) (s : Nat) := if r || decide (s < 5) then 0 else s

def Pre (r : Bool) (s : Nat) : Prop := s ≤ 255
def Post_gold (f : Bool → Nat → Nat) (r : Bool) (s : Nat) : Prop := (r = true → f r s = 0) ∧ (r = false → f r s = s)
def Post_rewrite (f : Bool → Nat → Nat) (r : Bool) (s : Nat) : Prop := (r = false → f r s = s) ∧ (r = true → f r s = 0)
def Post_weak (f : Bool → Nat → Nat) (r : Bool) (s : Nat) : Prop := (r = false ∧ 5 ≤ s → f r s = s) ∧ (r = true → f r s = 0)
def Post_unsound (f : Bool → Nat → Nat) (r : Bool) (s : Nat) : Prop := (r = false → f r s = s + 1) ∧ (r = true → f r s = 0)

theorem exp81_gold_sound : ∀ (r : Bool) (s : Nat), Pre r s → Post_gold syncResetZero r s := by
  intro r s hpre
  simp only [syncResetZero, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases r)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Bool → Nat → Nat) (r : Bool) (s : Nat), Pre r s → Post_gold g r s → g r s = syncResetZero r s := by
  intro g r s hpre hpost
  simp only [syncResetZero, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g r s <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Bool → Nat → Nat) (r : Bool) (s : Nat), Pre r s → (Post_gold g r s ↔ Post_rewrite g r s) := by
  intro g r s hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Bool → Nat → Nat) (r : Bool) (s : Nat), Pre r s → Post_gold g r s → Post_weak g r s := by
  intro g r s hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (r : Bool) (s : Nat), Pre r s → Post_weak f_bug r s := by
  intro r s hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases r)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre false 2 ∧ f_bug false 2 ≠ syncResetZero false 2 := by
  dsimp only [Pre, f_bug, syncResetZero]
  decide

theorem exp81_unsound_cex : Pre false 1 ∧ ¬ Post_unsound syncResetZero false 1 := by
  dsimp only [Pre, Post_unsound, syncResetZero]
  decide

theorem exp81_diff_0 : syncResetZero false 0 = 0 := by decide
theorem exp81_diff_1 : syncResetZero true 1 = 0 := by decide
theorem exp81_diff_2 : syncResetZero false 2 = 2 := by decide
theorem exp81_diff_3 : syncResetZero true 5 = 0 := by decide
theorem exp81_diff_4 : syncResetZero false 255 = 255 := by decide
theorem exp81_diff_5 : syncResetZero true 0 = 0 := by decide
theorem exp81_diff_6 : syncResetZero false 1 = 1 := by decide
theorem exp81_diff_7 : syncResetZero true 2 = 0 := by decide
theorem exp81_diff_8 : syncResetZero false 5 = 5 := by decide
theorem exp81_diff_9 : syncResetZero false 255 = 255 := by decide
theorem exp81_diff_10 : syncResetZero true 162 = 0 := by decide
theorem exp81_diff_11 : syncResetZero true 233 = 0 := by decide
theorem exp81_diff_12 : syncResetZero false 142 = 142 := by decide
theorem exp81_diff_13 : syncResetZero true 54 = 0 := by decide
theorem exp81_diff_14 : syncResetZero false 111 = 111 := by decide
theorem exp81_diff_15 : syncResetZero true 241 = 0 := by decide
theorem exp81_diff_16 : syncResetZero false 49 = 49 := by decide
theorem exp81_diff_17 : syncResetZero false 206 = 206 := by decide
theorem exp81_diff_18 : syncResetZero true 31 = 0 := by decide
theorem exp81_diff_19 : syncResetZero true 149 = 0 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
