-- Experiment 81 Task 16: finance_set_synthetic__my_utxo_double_spend_reject (finance)
def utxoDoubleSpendReject (seenAgain sameOutput : Bool) : Bool := !(seenAgain && sameOutput)

def f_bug (a b : Bool) := (!a) && (!b)

def Pre (a b : Bool) : Prop := True
def Post_gold (f : Bool → Bool → Bool) (a b : Bool) : Prop := (a = true ∧ b = true → f a b = false) ∧ (a = false ∨ b = false → f a b = true)
def Post_rewrite (f : Bool → Bool → Bool) (a b : Bool) : Prop := (b = false ∨ a = false → f a b = true) ∧ (b = true ∧ a = true → f a b = false)
def Post_weak (f : Bool → Bool → Bool) (a b : Bool) : Prop := (a = false ∧ b = false → f a b = true) ∧ (a = true ∧ b = true → f a b = false)
def Post_unsound (f : Bool → Bool → Bool) (a b : Bool) : Prop := (b = false ∨ a = false → f a b = true) ∧ (a = true ∨ b = true → f a b = false)

theorem exp81_gold_sound : ∀ (a b : Bool), Pre a b → Post_gold utxoDoubleSpendReject a b := by
  intro a b hpre
  simp only [utxoDoubleSpendReject, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases b)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Bool → Bool → Bool) (a b : Bool), Pre a b → Post_gold g a b → g a b = utxoDoubleSpendReject a b := by
  intro g a b hpre hpost
  simp only [utxoDoubleSpendReject, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g a b <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Bool → Bool → Bool) (a b : Bool), Pre a b → (Post_gold g a b ↔ Post_rewrite g a b) := by
  intro g a b hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Bool → Bool → Bool) (a b : Bool), Pre a b → Post_gold g a b → Post_weak g a b := by
  intro g a b hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (a b : Bool), Pre a b → Post_weak f_bug a b := by
  intro a b hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases b)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre true false ∧ f_bug true false ≠ utxoDoubleSpendReject true false := by
  dsimp only [Pre, f_bug, utxoDoubleSpendReject]
  decide

theorem exp81_unsound_cex : Pre true false ∧ ¬ Post_unsound utxoDoubleSpendReject true false := by
  dsimp only [Pre, Post_unsound, utxoDoubleSpendReject]
  decide

theorem exp81_diff_0 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_1 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_2 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_3 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_4 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_5 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_6 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_7 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_8 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_9 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_10 : utxoDoubleSpendReject true true = false := by decide
theorem exp81_diff_11 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_12 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_13 : utxoDoubleSpendReject false true = true := by decide
theorem exp81_diff_14 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_15 : utxoDoubleSpendReject false false = true := by decide
theorem exp81_diff_16 : utxoDoubleSpendReject false false = true := by decide
theorem exp81_diff_17 : utxoDoubleSpendReject true false = true := by decide
theorem exp81_diff_18 : utxoDoubleSpendReject false false = true := by decide
theorem exp81_diff_19 : utxoDoubleSpendReject false true = true := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
