-- Experiment 81 Task 21: hardware_set_synthetic__my_branch_counter_taken (hardware)
def branchCounterTaken (counter : Nat) : Bool := decide (2 ≤ counter)

def f_bug (c : Nat) := decide (3 ≤ c)

def Pre (c : Nat) : Prop := c ≤ 3
def Post_gold (f : Nat → Bool) (c : Nat) : Prop := (2 ≤ c → f c = true) ∧ (c ≤ 1 → f c = false)
def Post_rewrite (f : Nat → Bool) (c : Nat) : Prop := (c ≤ 1 → f c = false) ∧ (2 ≤ c → f c = true)
def Post_weak (f : Nat → Bool) (c : Nat) : Prop := (c ≤ 1 → f c = false) ∧ (3 ≤ c → f c = true)
def Post_unsound (f : Nat → Bool) (c : Nat) : Prop := (c ≤ 1 → f c = false) ∧ (1 ≤ c → f c = true)

theorem exp81_gold_sound : ∀ (c : Nat), Pre c → Post_gold branchCounterTaken c := by
  intro c hpre
  simp only [branchCounterTaken, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases c)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Bool) (c : Nat), Pre c → Post_gold g c → g c = branchCounterTaken c := by
  intro g c hpre hpost
  simp only [branchCounterTaken, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g c <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Bool) (c : Nat), Pre c → (Post_gold g c ↔ Post_rewrite g c) := by
  intro g c hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Bool) (c : Nat), Pre c → Post_gold g c → Post_weak g c := by
  intro g c hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (c : Nat), Pre c → Post_weak f_bug c := by
  intro c hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases c)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 2 ∧ f_bug 2 ≠ branchCounterTaken 2 := by
  dsimp only [Pre, f_bug, branchCounterTaken]
  decide

theorem exp81_unsound_cex : Pre 1 ∧ ¬ Post_unsound branchCounterTaken 1 := by
  dsimp only [Pre, Post_unsound, branchCounterTaken]
  decide

theorem exp81_diff_0 : branchCounterTaken 0 = false := by decide
theorem exp81_diff_1 : branchCounterTaken 1 = false := by decide
theorem exp81_diff_2 : branchCounterTaken 2 = true := by decide
theorem exp81_diff_3 : branchCounterTaken 3 = true := by decide
theorem exp81_diff_4 : branchCounterTaken 0 = false := by decide
theorem exp81_diff_5 : branchCounterTaken 1 = false := by decide
theorem exp81_diff_6 : branchCounterTaken 2 = true := by decide
theorem exp81_diff_7 : branchCounterTaken 3 = true := by decide
theorem exp81_diff_8 : branchCounterTaken 0 = false := by decide
theorem exp81_diff_9 : branchCounterTaken 2 = true := by decide
theorem exp81_diff_10 : branchCounterTaken 3 = true := by decide
theorem exp81_diff_11 : branchCounterTaken 2 = true := by decide
theorem exp81_diff_12 : branchCounterTaken 3 = true := by decide
theorem exp81_diff_13 : branchCounterTaken 0 = false := by decide
theorem exp81_diff_14 : branchCounterTaken 3 = true := by decide
theorem exp81_diff_15 : branchCounterTaken 3 = true := by decide
theorem exp81_diff_16 : branchCounterTaken 1 = false := by decide
theorem exp81_diff_17 : branchCounterTaken 0 = false := by decide
theorem exp81_diff_18 : branchCounterTaken 2 = true := by decide
theorem exp81_diff_19 : branchCounterTaken 2 = true := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
