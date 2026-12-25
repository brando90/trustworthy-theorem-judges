-- Experiment 81 Task 38: rfc_set_real__my_email_quoted_pair_needed (rfc)
def emailQuotedPairNeeded (c : Nat) : Bool := decide (c = 34 ∨ c = 92)

def f_bug (c : Nat) := decide (c = 34)

def Pre (c : Nat) : Prop := c ≤ 127
def Post_gold (f : Nat → Bool) (c : Nat) : Prop := (c = 34 ∨ c = 92 → f c = true) ∧ (c ≠ 34 ∧ c ≠ 92 → f c = false)
def Post_rewrite (f : Nat → Bool) (c : Nat) : Prop := (c ≠ 92 ∧ c ≠ 34 → f c = false) ∧ (c = 92 ∨ c = 34 → f c = true)
def Post_weak (f : Nat → Bool) (c : Nat) : Prop := (c ≠ 92 ∧ c ≠ 34 → f c = false) ∧ (c = 34 → f c = true)
def Post_unsound (f : Nat → Bool) (c : Nat) : Prop := (c ≠ 92 ∧ c ≠ 34 → f c = false) ∧ (c = 34 ∨ c = 92 ∨ c = 35 → f c = true)

theorem exp81_gold_sound : ∀ (c : Nat), Pre c → Post_gold emailQuotedPairNeeded c := by
  intro c hpre
  simp only [emailQuotedPairNeeded, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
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

theorem exp81_gold_unique : ∀ (g : Nat → Bool) (c : Nat), Pre c → Post_gold g c → g c = emailQuotedPairNeeded c := by
  intro g c hpre hpost
  simp only [emailQuotedPairNeeded, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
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

theorem exp81_weak_bug_diff : Pre 92 ∧ f_bug 92 ≠ emailQuotedPairNeeded 92 := by
  dsimp only [Pre, f_bug, emailQuotedPairNeeded]
  decide

theorem exp81_unsound_cex : Pre 35 ∧ ¬ Post_unsound emailQuotedPairNeeded 35 := by
  dsimp only [Pre, Post_unsound, emailQuotedPairNeeded]
  decide

theorem exp81_diff_0 : emailQuotedPairNeeded 0 = false := by decide
theorem exp81_diff_1 : emailQuotedPairNeeded 9 = false := by decide
theorem exp81_diff_2 : emailQuotedPairNeeded 10 = false := by decide
theorem exp81_diff_3 : emailQuotedPairNeeded 11 = false := by decide
theorem exp81_diff_4 : emailQuotedPairNeeded 13 = false := by decide
theorem exp81_diff_5 : emailQuotedPairNeeded 32 = false := by decide
theorem exp81_diff_6 : emailQuotedPairNeeded 34 = true := by decide
theorem exp81_diff_7 : emailQuotedPairNeeded 35 = false := by decide
theorem exp81_diff_8 : emailQuotedPairNeeded 92 = true := by decide
theorem exp81_diff_9 : emailQuotedPairNeeded 127 = false := by decide
theorem exp81_diff_10 : emailQuotedPairNeeded 64 = false := by decide
theorem exp81_diff_11 : emailQuotedPairNeeded 30 = false := by decide
theorem exp81_diff_12 : emailQuotedPairNeeded 61 = false := by decide
theorem exp81_diff_13 : emailQuotedPairNeeded 101 = false := by decide
theorem exp81_diff_14 : emailQuotedPairNeeded 126 = false := by decide
theorem exp81_diff_15 : emailQuotedPairNeeded 124 = false := by decide
theorem exp81_diff_16 : emailQuotedPairNeeded 21 = false := by decide
theorem exp81_diff_17 : emailQuotedPairNeeded 37 = false := by decide
theorem exp81_diff_18 : emailQuotedPairNeeded 59 = false := by decide
theorem exp81_diff_19 : emailQuotedPairNeeded 97 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
