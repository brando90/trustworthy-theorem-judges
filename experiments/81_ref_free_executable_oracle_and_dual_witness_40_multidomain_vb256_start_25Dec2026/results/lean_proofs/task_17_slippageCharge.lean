-- Experiment 81 Task 17: finance_set_synthetic__my_slippage_charge (finance)
def slippageCharge (baseBps qty tierBps : Nat) : Nat := baseBps + qty * tierBps

def f_bug (b q t : Nat) := if 5 ≤ q then b + q * t else b

def Pre (b q t : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat → Nat) (b q t : Nat) : Prop := (q = 0 → f b q t = b) ∧ (1 ≤ q → f b q t = b + q * t)
def Post_rewrite (f : Nat → Nat → Nat → Nat) (b q t : Nat) : Prop := (1 ≤ q → f b q t = t * q + b) ∧ (q = 0 → f b q t = b)
def Post_weak (f : Nat → Nat → Nat → Nat) (b q t : Nat) : Prop := (5 ≤ q → f b q t = b + q * t) ∧ (q = 0 → f b q t = b)
def Post_unsound (f : Nat → Nat → Nat → Nat) (b q t : Nat) : Prop := (1 ≤ q → f b q t = b + q * t + 1) ∧ (q = 0 → f b q t = b)

theorem exp81_gold_sound : ∀ (b q t : Nat), Pre b q t → Post_gold slippageCharge b q t := by
  intro b q t hpre
  simp only [slippageCharge, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases b)
    all_goals (try cases t)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat) (b q t : Nat), Pre b q t → Post_gold g b q t → g b q t = slippageCharge b q t := by
  intro g b q t hpre hpost
  simp only [slippageCharge, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g b q t <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat) (b q t : Nat), Pre b q t → (Post_gold g b q t ↔ Post_rewrite g b q t) := by
  intro g b q t hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat) (b q t : Nat), Pre b q t → Post_gold g b q t → Post_weak g b q t := by
  intro g b q t hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (b q t : Nat), Pre b q t → Post_weak f_bug b q t := by
  intro b q t hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases b)
    all_goals (try cases t)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 10 2 3 ∧ f_bug 10 2 3 ≠ slippageCharge 10 2 3 := by
  dsimp only [Pre, f_bug, slippageCharge]
  decide

theorem exp81_unsound_cex : Pre 10 1 1 ∧ ¬ Post_unsound slippageCharge 10 1 1 := by
  dsimp only [Pre, Post_unsound, slippageCharge]
  decide

theorem exp81_diff_0 : slippageCharge 0 0 0 = 0 := by decide
theorem exp81_diff_1 : slippageCharge 1 1 1 = 2 := by decide
theorem exp81_diff_2 : slippageCharge 2 2 2 = 6 := by decide
theorem exp81_diff_3 : slippageCharge 3 3 3 = 12 := by decide
theorem exp81_diff_4 : slippageCharge 5 5 5 = 30 := by decide
theorem exp81_diff_5 : slippageCharge 9 9 9 = 90 := by decide
theorem exp81_diff_6 : slippageCharge 10 10 10 = 110 := by decide
theorem exp81_diff_7 : slippageCharge 13 13 13 = 182 := by decide
theorem exp81_diff_8 : slippageCharge 32 32 32 = 1056 := by decide
theorem exp81_diff_9 : slippageCharge 34 34 34 = 1190 := by decide
theorem exp81_diff_10 : slippageCharge 64 64 64 = 4160 := by decide
theorem exp81_diff_11 : slippageCharge 65 65 65 = 4290 := by decide
theorem exp81_diff_12 : slippageCharge 92 92 92 = 8556 := by decide
theorem exp81_diff_13 : slippageCharge 83 5 44 = 303 := by decide
theorem exp81_diff_14 : slippageCharge 16 20 72 = 1456 := by decide
theorem exp81_diff_15 : slippageCharge 9 74 71 = 5263 := by decide
theorem exp81_diff_16 : slippageCharge 49 60 1 = 109 := by decide
theorem exp81_diff_17 : slippageCharge 13 47 73 = 3444 := by decide
theorem exp81_diff_18 : slippageCharge 32 1 27 = 59 := by decide
theorem exp81_diff_19 : slippageCharge 73 69 18 = 1315 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
