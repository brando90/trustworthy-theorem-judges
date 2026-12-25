-- Experiment 81 Task 39: rfc_set_real__my_json_ws_char (rfc)
def jsonWsChar (c : Nat) : Bool := decide (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13)

def f_bug (c : Nat) := decide (c = 32 ∨ c = 9)

def Pre (c : Nat) : Prop := c ≤ 127
def Post_gold (f : Nat → Bool) (c : Nat) : Prop := (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 → f c = true) ∧ (c ≠ 32 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 → f c = false)
def Post_rewrite (f : Nat → Bool) (c : Nat) : Prop := (c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 9 ∧ c ≠ 32 → f c = false) ∧ (c = 13 ∨ c = 10 ∨ c = 9 ∨ c = 32 → f c = true)
def Post_weak (f : Nat → Bool) (c : Nat) : Prop := (c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 9 ∧ c ≠ 32 → f c = false) ∧ (c = 32 ∨ c = 9 → f c = true)
def Post_unsound (f : Nat → Bool) (c : Nat) : Prop := (c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 9 ∧ c ≠ 32 → f c = false) ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 ∨ c = 11 → f c = true)

theorem exp81_gold_sound : ∀ (c : Nat), Pre c → Post_gold jsonWsChar c := by
  intro c hpre
  simp only [jsonWsChar, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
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

theorem exp81_gold_unique : ∀ (g : Nat → Bool) (c : Nat), Pre c → Post_gold g c → g c = jsonWsChar c := by
  intro g c hpre hpost
  simp only [jsonWsChar, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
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

theorem exp81_weak_bug_diff : Pre 10 ∧ f_bug 10 ≠ jsonWsChar 10 := by
  dsimp only [Pre, f_bug, jsonWsChar]
  decide

theorem exp81_unsound_cex : Pre 11 ∧ ¬ Post_unsound jsonWsChar 11 := by
  dsimp only [Pre, Post_unsound, jsonWsChar]
  decide

theorem exp81_diff_0 : jsonWsChar 0 = false := by decide
theorem exp81_diff_1 : jsonWsChar 9 = true := by decide
theorem exp81_diff_2 : jsonWsChar 10 = true := by decide
theorem exp81_diff_3 : jsonWsChar 11 = false := by decide
theorem exp81_diff_4 : jsonWsChar 13 = true := by decide
theorem exp81_diff_5 : jsonWsChar 32 = true := by decide
theorem exp81_diff_6 : jsonWsChar 34 = false := by decide
theorem exp81_diff_7 : jsonWsChar 35 = false := by decide
theorem exp81_diff_8 : jsonWsChar 92 = false := by decide
theorem exp81_diff_9 : jsonWsChar 127 = false := by decide
theorem exp81_diff_10 : jsonWsChar 54 = false := by decide
theorem exp81_diff_11 : jsonWsChar 80 = false := by decide
theorem exp81_diff_12 : jsonWsChar 125 = false := by decide
theorem exp81_diff_13 : jsonWsChar 109 = false := by decide
theorem exp81_diff_14 : jsonWsChar 16 = false := by decide
theorem exp81_diff_15 : jsonWsChar 20 = false := by decide
theorem exp81_diff_16 : jsonWsChar 115 = false := by decide
theorem exp81_diff_17 : jsonWsChar 121 = false := by decide
theorem exp81_diff_18 : jsonWsChar 2 = false := by decide
theorem exp81_diff_19 : jsonWsChar 63 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
