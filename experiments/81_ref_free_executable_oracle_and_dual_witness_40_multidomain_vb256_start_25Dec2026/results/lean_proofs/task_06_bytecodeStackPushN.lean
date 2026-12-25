-- Experiment 81 Task 6: compilers_set_synthetic__my_bytecode_stack_push_n (compilers)
def bytecodeStackPushN (depth n maxDepth : Nat) : Nat := if depth + n ≤ maxDepth then depth + n else maxDepth

def f_bug (d n m : Nat) := if d + n + 3 ≤ m then d + n else m

def Pre (d n m : Nat) : Prop := 1 ≤ m ∧ d ≤ m
def Post_gold (f : Nat → Nat → Nat → Nat) (d n m : Nat) : Prop := (d + n ≤ m → f d n m = d + n) ∧ (m + 1 ≤ d + n → f d n m = m)
def Post_rewrite (f : Nat → Nat → Nat → Nat) (d n m : Nat) : Prop := (m + 1 ≤ n + d → f d n m = m) ∧ (n + d ≤ m → f d n m = n + d)
def Post_weak (f : Nat → Nat → Nat → Nat) (d n m : Nat) : Prop := (m + 1 ≤ d + n → f d n m = m) ∧ (d + n + 3 ≤ m → f d n m = d + n)
def Post_unsound (f : Nat → Nat → Nat → Nat) (d n m : Nat) : Prop := (m + 1 ≤ d + n → f d n m = m) ∧ (d + n ≤ m → f d n m = m)

theorem exp81_gold_sound : ∀ (d n m : Nat), Pre d n m → Post_gold bytecodeStackPushN d n m := by
  intro d n m hpre
  simp only [bytecodeStackPushN, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases d)
    all_goals (try cases m)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat) (d n m : Nat), Pre d n m → Post_gold g d n m → g d n m = bytecodeStackPushN d n m := by
  intro g d n m hpre hpost
  simp only [bytecodeStackPushN, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g d n m <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat) (d n m : Nat), Pre d n m → (Post_gold g d n m ↔ Post_rewrite g d n m) := by
  intro g d n m hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat) (d n m : Nat), Pre d n m → Post_gold g d n m → Post_weak g d n m := by
  intro g d n m hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (d n m : Nat), Pre d n m → Post_weak f_bug d n m := by
  intro d n m hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases d)
    all_goals (try cases m)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 1 3 ∧ f_bug 1 1 3 ≠ bytecodeStackPushN 1 1 3 := by
  dsimp only [Pre, f_bug, bytecodeStackPushN]
  decide

theorem exp81_unsound_cex : Pre 1 1 5 ∧ ¬ Post_unsound bytecodeStackPushN 1 1 5 := by
  dsimp only [Pre, Post_unsound, bytecodeStackPushN]
  decide

theorem exp81_diff_0 : bytecodeStackPushN 0 0 1 = 0 := by decide
theorem exp81_diff_1 : bytecodeStackPushN 2 1 2 = 2 := by decide
theorem exp81_diff_2 : bytecodeStackPushN 1 5 5 = 5 := by decide
theorem exp81_diff_3 : bytecodeStackPushN 0 10 10 = 10 := by decide
theorem exp81_diff_4 : bytecodeStackPushN 50 0 50 = 50 := by decide
theorem exp81_diff_5 : bytecodeStackPushN 1 1 1 = 1 := by decide
theorem exp81_diff_6 : bytecodeStackPushN 0 5 2 = 2 := by decide
theorem exp81_diff_7 : bytecodeStackPushN 5 10 5 = 5 := by decide
theorem exp81_diff_8 : bytecodeStackPushN 1 0 10 = 1 := by decide
theorem exp81_diff_9 : bytecodeStackPushN 0 1 50 = 1 := by decide
theorem exp81_diff_10 : bytecodeStackPushN 11 0 21 = 11 := by decide
theorem exp81_diff_11 : bytecodeStackPushN 9 27 28 = 28 := by decide
theorem exp81_diff_12 : bytecodeStackPushN 29 8 40 = 37 := by decide
theorem exp81_diff_13 : bytecodeStackPushN 7 7 20 = 14 := by decide
theorem exp81_diff_14 : bytecodeStackPushN 7 30 27 = 27 := by decide
theorem exp81_diff_15 : bytecodeStackPushN 0 7 30 = 7 := by decide
theorem exp81_diff_16 : bytecodeStackPushN 1 20 4 = 4 := by decide
theorem exp81_diff_17 : bytecodeStackPushN 2 2 14 = 4 := by decide
theorem exp81_diff_18 : bytecodeStackPushN 1 13 37 = 14 := by decide
theorem exp81_diff_19 : bytecodeStackPushN 22 1 28 = 23 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
