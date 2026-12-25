-- Experiment 81 Task 2: aerospace_set_synthetic__my_command_window (aerospace)
def commandWindow (nowMs openMs closeMs : Nat) : Bool := decide (openMs ≤ nowMs ∧ nowMs ≤ closeMs)

def f_bug (now o c : Nat) := decide (o + 5 ≤ now ∧ now ≤ c)

def Pre (now o c : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat → Bool) (now o c : Nat) : Prop := (o ≤ now ∧ now ≤ c → f now o c = true) ∧ (now + 1 ≤ o ∨ c + 1 ≤ now → f now o c = false)
def Post_rewrite (f : Nat → Nat → Nat → Bool) (now o c : Nat) : Prop := (c + 1 ≤ now ∨ now + 1 ≤ o → f now o c = false) ∧ (now ≤ c ∧ o ≤ now → f now o c = true)
def Post_weak (f : Nat → Nat → Nat → Bool) (now o c : Nat) : Prop := (c + 1 ≤ now ∨ now + 1 ≤ o → f now o c = false) ∧ (o + 5 ≤ now ∧ now ≤ c → f now o c = true)
def Post_unsound (f : Nat → Nat → Nat → Bool) (now o c : Nat) : Prop := (c + 1 ≤ now ∨ now + 1 ≤ o → f now o c = false) ∧ (o ≤ now ∧ now ≤ c + 1 → f now o c = true)

theorem exp81_gold_sound : ∀ (now o c : Nat), Pre now o c → Post_gold commandWindow now o c := by
  intro now o c hpre
  simp only [commandWindow, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases now)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Bool) (now o c : Nat), Pre now o c → Post_gold g now o c → g now o c = commandWindow now o c := by
  intro g now o c hpre hpost
  simp only [commandWindow, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g now o c <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Bool) (now o c : Nat), Pre now o c → (Post_gold g now o c ↔ Post_rewrite g now o c) := by
  intro g now o c hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Bool) (now o c : Nat), Pre now o c → Post_gold g now o c → Post_weak g now o c := by
  intro g now o c hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (now o c : Nat), Pre now o c → Post_weak f_bug now o c := by
  intro now o c hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases now)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 10 10 20 ∧ f_bug 10 10 20 ≠ commandWindow 10 10 20 := by
  dsimp only [Pre, f_bug, commandWindow]
  decide

theorem exp81_unsound_cex : Pre 21 10 20 ∧ ¬ Post_unsound commandWindow 21 10 20 := by
  dsimp only [Pre, Post_unsound, commandWindow]
  decide

theorem exp81_diff_0 : commandWindow 0 0 0 = true := by decide
theorem exp81_diff_1 : commandWindow 1 1 1 = true := by decide
theorem exp81_diff_2 : commandWindow 2 2 2 = true := by decide
theorem exp81_diff_3 : commandWindow 3 3 3 = true := by decide
theorem exp81_diff_4 : commandWindow 5 5 5 = true := by decide
theorem exp81_diff_5 : commandWindow 9 9 9 = true := by decide
theorem exp81_diff_6 : commandWindow 10 10 10 = true := by decide
theorem exp81_diff_7 : commandWindow 13 13 13 = true := by decide
theorem exp81_diff_8 : commandWindow 32 32 32 = true := by decide
theorem exp81_diff_9 : commandWindow 34 34 34 = true := by decide
theorem exp81_diff_10 : commandWindow 64 64 64 = true := by decide
theorem exp81_diff_11 : commandWindow 65 65 65 = true := by decide
theorem exp81_diff_12 : commandWindow 92 92 92 = true := by decide
theorem exp81_diff_13 : commandWindow 42 48 66 = false := by decide
theorem exp81_diff_14 : commandWindow 96 44 37 = false := by decide
theorem exp81_diff_15 : commandWindow 14 30 41 = false := by decide
theorem exp81_diff_16 : commandWindow 46 41 38 = false := by decide
theorem exp81_diff_17 : commandWindow 75 17 84 = true := by decide
theorem exp81_diff_18 : commandWindow 37 62 39 = false := by decide
theorem exp81_diff_19 : commandWindow 97 67 21 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
