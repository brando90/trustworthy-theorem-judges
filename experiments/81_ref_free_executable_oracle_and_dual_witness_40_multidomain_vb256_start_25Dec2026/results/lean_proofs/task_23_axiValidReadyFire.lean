-- Experiment 81 Task 23: hardware_set_synthetic__my_axi_valid_ready_fire (hardware)
def axiValidReadyFire (valid ready : Bool) : Bool := valid && ready

def f_bug (v r : Bool) := v || r

def Pre (v r : Bool) : Prop := True
def Post_gold (f : Bool → Bool → Bool) (v r : Bool) : Prop := (v = true ∧ r = true → f v r = true) ∧ (v = false ∨ r = false → f v r = false)
def Post_rewrite (f : Bool → Bool → Bool) (v r : Bool) : Prop := (r = false ∨ v = false → f v r = false) ∧ (r = true ∧ v = true → f v r = true)
def Post_weak (f : Bool → Bool → Bool) (v r : Bool) : Prop := (v = false ∧ r = false → f v r = false) ∧ (v = true ∧ r = true → f v r = true)
def Post_unsound (f : Bool → Bool → Bool) (v r : Bool) : Prop := (r = false ∨ v = false → f v r = false) ∧ (v = true ∨ r = true → f v r = true)

theorem exp81_gold_sound : ∀ (v r : Bool), Pre v r → Post_gold axiValidReadyFire v r := by
  intro v r hpre
  simp only [axiValidReadyFire, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases v)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Bool → Bool → Bool) (v r : Bool), Pre v r → Post_gold g v r → g v r = axiValidReadyFire v r := by
  intro g v r hpre hpost
  simp only [axiValidReadyFire, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g v r <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Bool → Bool → Bool) (v r : Bool), Pre v r → (Post_gold g v r ↔ Post_rewrite g v r) := by
  intro g v r hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Bool → Bool → Bool) (v r : Bool), Pre v r → Post_gold g v r → Post_weak g v r := by
  intro g v r hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (v r : Bool), Pre v r → Post_weak f_bug v r := by
  intro v r hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases v)
    all_goals (try cases r)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre true false ∧ f_bug true false ≠ axiValidReadyFire true false := by
  dsimp only [Pre, f_bug, axiValidReadyFire]
  decide

theorem exp81_unsound_cex : Pre true false ∧ ¬ Post_unsound axiValidReadyFire true false := by
  dsimp only [Pre, Post_unsound, axiValidReadyFire]
  decide

theorem exp81_diff_0 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_1 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_2 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_3 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_4 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_5 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_6 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_7 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_8 : axiValidReadyFire false false = false := by decide
theorem exp81_diff_9 : axiValidReadyFire true true = true := by decide
theorem exp81_diff_10 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_11 : axiValidReadyFire false false = false := by decide
theorem exp81_diff_12 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_13 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_14 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_15 : axiValidReadyFire true false = false := by decide
theorem exp81_diff_16 : axiValidReadyFire true true = true := by decide
theorem exp81_diff_17 : axiValidReadyFire false true = false := by decide
theorem exp81_diff_18 : axiValidReadyFire false false = false := by decide
theorem exp81_diff_19 : axiValidReadyFire false false = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
