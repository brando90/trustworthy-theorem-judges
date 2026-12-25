-- Experiment 81 Task 19: gov_cert_set_synthetic__my_abac_deny_default (gov_cert)
def abacDenyDefault (auth clear purpose : Bool) : Bool := auth && clear && purpose

def f_bug (a c p : Bool) := a || c || p

def Pre (a c p : Bool) : Prop := True
def Post_gold (f : Bool → Bool → Bool → Bool) (a c p : Bool) : Prop := (a = true ∧ c = true ∧ p = true → f a c p = true) ∧ (a = false ∨ c = false ∨ p = false → f a c p = false)
def Post_rewrite (f : Bool → Bool → Bool → Bool) (a c p : Bool) : Prop := (p = false ∨ c = false ∨ a = false → f a c p = false) ∧ (p = true ∧ c = true ∧ a = true → f a c p = true)
def Post_weak (f : Bool → Bool → Bool → Bool) (a c p : Bool) : Prop := (a = false ∧ c = false ∧ p = false → f a c p = false) ∧ (a = true ∧ c = true ∧ p = true → f a c p = true)
def Post_unsound (f : Bool → Bool → Bool → Bool) (a c p : Bool) : Prop := (p = false ∨ c = false ∨ a = false → f a c p = false) ∧ (a = true ∧ c = true → f a c p = true)

theorem exp81_gold_sound : ∀ (a c p : Bool), Pre a c p → Post_gold abacDenyDefault a c p := by
  intro a c p hpre
  simp only [abacDenyDefault, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases p)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Bool → Bool → Bool → Bool) (a c p : Bool), Pre a c p → Post_gold g a c p → g a c p = abacDenyDefault a c p := by
  intro g a c p hpre hpost
  simp only [abacDenyDefault, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g a c p <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Bool → Bool → Bool → Bool) (a c p : Bool), Pre a c p → (Post_gold g a c p ↔ Post_rewrite g a c p) := by
  intro g a c p hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Bool → Bool → Bool → Bool) (a c p : Bool), Pre a c p → Post_gold g a c p → Post_weak g a c p := by
  intro g a c p hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (a c p : Bool), Pre a c p → Post_weak f_bug a c p := by
  intro a c p hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases p)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre true false false ∧ f_bug true false false ≠ abacDenyDefault true false false := by
  dsimp only [Pre, f_bug, abacDenyDefault]
  decide

theorem exp81_unsound_cex : Pre true true false ∧ ¬ Post_unsound abacDenyDefault true true false := by
  dsimp only [Pre, Post_unsound, abacDenyDefault]
  decide

theorem exp81_diff_0 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_1 : abacDenyDefault true false true = false := by decide
theorem exp81_diff_2 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_3 : abacDenyDefault true false true = false := by decide
theorem exp81_diff_4 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_5 : abacDenyDefault true false true = false := by decide
theorem exp81_diff_6 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_7 : abacDenyDefault true false true = false := by decide
theorem exp81_diff_8 : abacDenyDefault true false false = false := by decide
theorem exp81_diff_9 : abacDenyDefault false false false = false := by decide
theorem exp81_diff_10 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_11 : abacDenyDefault false false true = false := by decide
theorem exp81_diff_12 : abacDenyDefault true false false = false := by decide
theorem exp81_diff_13 : abacDenyDefault true true false = false := by decide
theorem exp81_diff_14 : abacDenyDefault true false false = false := by decide
theorem exp81_diff_15 : abacDenyDefault true false true = false := by decide
theorem exp81_diff_16 : abacDenyDefault true false true = false := by decide
theorem exp81_diff_17 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_18 : abacDenyDefault false true false = false := by decide
theorem exp81_diff_19 : abacDenyDefault true false false = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
