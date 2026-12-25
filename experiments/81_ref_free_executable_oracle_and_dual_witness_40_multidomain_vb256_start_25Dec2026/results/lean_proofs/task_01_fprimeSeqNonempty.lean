-- Experiment 81 Task 1: aerospace_set_real__my_fprime_sequence_nonempty (aerospace)
def fprimeSeqNonempty (n : Nat) : Bool := decide (1 ≤ n)

def f_bug (n : Nat) := decide (5 ≤ n)

def Pre (n : Nat) : Prop := True
def Post_gold (f : Nat → Bool) (n : Nat) : Prop := (1 ≤ n → f n = true) ∧ (n = 0 → f n = false)
def Post_rewrite (f : Nat → Bool) (n : Nat) : Prop := (n = 0 → f n = false) ∧ (1 ≤ n → f n = true)
def Post_weak (f : Nat → Bool) (n : Nat) : Prop := (n = 0 → f n = false) ∧ (5 ≤ n → f n = true)
def Post_unsound (f : Nat → Bool) (n : Nat) : Prop := (n = 0 → f n = false) ∧ (0 ≤ n → f n = true)

theorem exp81_gold_sound : ∀ (n : Nat), Pre n → Post_gold fprimeSeqNonempty n := by
  intro n hpre
  simp only [fprimeSeqNonempty, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases n)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Bool) (n : Nat), Pre n → Post_gold g n → g n = fprimeSeqNonempty n := by
  intro g n hpre hpost
  simp only [fprimeSeqNonempty, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g n <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Bool) (n : Nat), Pre n → (Post_gold g n ↔ Post_rewrite g n) := by
  intro g n hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Bool) (n : Nat), Pre n → Post_gold g n → Post_weak g n := by
  intro g n hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (n : Nat), Pre n → Post_weak f_bug n := by
  intro n hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases n)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 ∧ f_bug 1 ≠ fprimeSeqNonempty 1 := by
  dsimp only [Pre, f_bug, fprimeSeqNonempty]
  decide

theorem exp81_unsound_cex : Pre 0 ∧ ¬ Post_unsound fprimeSeqNonempty 0 := by
  dsimp only [Pre, Post_unsound, fprimeSeqNonempty]
  decide

theorem exp81_diff_0 : fprimeSeqNonempty 0 = false := by decide
theorem exp81_diff_1 : fprimeSeqNonempty 1 = true := by decide
theorem exp81_diff_2 : fprimeSeqNonempty 2 = true := by decide
theorem exp81_diff_3 : fprimeSeqNonempty 3 = true := by decide
theorem exp81_diff_4 : fprimeSeqNonempty 5 = true := by decide
theorem exp81_diff_5 : fprimeSeqNonempty 9 = true := by decide
theorem exp81_diff_6 : fprimeSeqNonempty 10 = true := by decide
theorem exp81_diff_7 : fprimeSeqNonempty 13 = true := by decide
theorem exp81_diff_8 : fprimeSeqNonempty 32 = true := by decide
theorem exp81_diff_9 : fprimeSeqNonempty 34 = true := by decide
theorem exp81_diff_10 : fprimeSeqNonempty 64 = true := by decide
theorem exp81_diff_11 : fprimeSeqNonempty 65 = true := by decide
theorem exp81_diff_12 : fprimeSeqNonempty 92 = true := by decide
theorem exp81_diff_13 : fprimeSeqNonempty 99 = true := by decide
theorem exp81_diff_14 : fprimeSeqNonempty 51 = true := by decide
theorem exp81_diff_15 : fprimeSeqNonempty 57 = true := by decide
theorem exp81_diff_16 : fprimeSeqNonempty 15 = true := by decide
theorem exp81_diff_17 : fprimeSeqNonempty 79 = true := by decide
theorem exp81_diff_18 : fprimeSeqNonempty 30 = true := by decide
theorem exp81_diff_19 : fprimeSeqNonempty 45 = true := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
