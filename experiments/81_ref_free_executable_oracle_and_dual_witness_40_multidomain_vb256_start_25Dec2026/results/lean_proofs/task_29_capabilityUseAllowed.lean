-- Experiment 81 Task 29: memory_bugs_set_synthetic__my_capability_use_allowed (memory_bugs)
def capabilityUseAllowed (issued revoked : Nat) : Bool := decide (issued = 1 ∧ revoked = 0)

def f_bug (i r : Nat) := decide (i = 1 ∨ r = 0)

def Pre (i r : Nat) : Prop := i ≤ 1 ∧ r ≤ 1
def Post_gold (f : Nat → Nat → Bool) (i r : Nat) : Prop := (i = 1 ∧ r = 0 → f i r = true) ∧ (i = 0 ∨ r = 1 → f i r = false)
def Post_rewrite (f : Nat → Nat → Bool) (i r : Nat) : Prop := (r = 1 ∨ i = 0 → f i r = false) ∧ (r = 0 ∧ i = 1 → f i r = true)
def Post_weak (f : Nat → Nat → Bool) (i r : Nat) : Prop := (i = 0 ∧ r = 1 → f i r = false) ∧ (i = 1 ∧ r = 0 → f i r = true)
def Post_unsound (f : Nat → Nat → Bool) (i r : Nat) : Prop := (r = 1 ∨ i = 0 → f i r = false) ∧ (i = 1 ∨ r = 0 → f i r = true)

theorem exp81_gold_sound : ∀ (i r : Nat), Pre i r → Post_gold capabilityUseAllowed i r := by
  intro i r hpre
  simp only [capabilityUseAllowed, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases i)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool) (i r : Nat), Pre i r → Post_gold g i r → g i r = capabilityUseAllowed i r := by
  intro g i r hpre hpost
  simp only [capabilityUseAllowed, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g i r <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool) (i r : Nat), Pre i r → (Post_gold g i r ↔ Post_rewrite g i r) := by
  intro g i r hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool) (i r : Nat), Pre i r → Post_gold g i r → Post_weak g i r := by
  intro g i r hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (i r : Nat), Pre i r → Post_weak f_bug i r := by
  intro i r hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases i)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 1 ∧ f_bug 1 1 ≠ capabilityUseAllowed 1 1 := by
  dsimp only [Pre, f_bug, capabilityUseAllowed]
  decide

theorem exp81_unsound_cex : Pre 1 1 ∧ ¬ Post_unsound capabilityUseAllowed 1 1 := by
  dsimp only [Pre, Post_unsound, capabilityUseAllowed]
  decide

theorem exp81_diff_0 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_1 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_2 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_3 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_4 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_5 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_6 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_7 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_8 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_9 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_10 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_11 : capabilityUseAllowed 0 1 = false := by decide
theorem exp81_diff_12 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_13 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_14 : capabilityUseAllowed 1 1 = false := by decide
theorem exp81_diff_15 : capabilityUseAllowed 1 1 = false := by decide
theorem exp81_diff_16 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_17 : capabilityUseAllowed 1 1 = false := by decide
theorem exp81_diff_18 : capabilityUseAllowed 1 0 = true := by decide
theorem exp81_diff_19 : capabilityUseAllowed 0 0 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
