-- Experiment 81 Task 24: hypervisor_set_synthetic__my_boot_measure_extend (hypervisor)
def bootMeasureExtend (prev image stage : Nat) : Nat := (prev * 167 + image * 13 + stage) % 256

def f_bug (p i s : Nat) := if 5 ≤ s then (p * 167 + i * 13 + s) % 256 else (p * 167 + i * 13) % 256

def Pre (p i s : Nat) : Prop := p ≤ 1000000 ∧ i ≤ 1000000 ∧ s ≤ 1000000
def Post_gold (f : Nat → Nat → Nat → Nat) (p i s : Nat) : Prop := (s = 0 → f p i s = (p * 167 + i * 13) % 256) ∧ (1 ≤ s → f p i s = (p * 167 + i * 13 + s) % 256)
def Post_rewrite (f : Nat → Nat → Nat → Nat) (p i s : Nat) : Prop := (1 ≤ s → f p i s = (s + 13 * i + 167 * p) % 256) ∧ (s = 0 → f p i s = (13 * i + 167 * p) % 256)
def Post_weak (f : Nat → Nat → Nat → Nat) (p i s : Nat) : Prop := (5 ≤ s → f p i s = (p * 167 + i * 13 + s) % 256) ∧ (s = 0 → f p i s = (p * 167 + i * 13) % 256)
def Post_unsound (f : Nat → Nat → Nat → Nat) (p i s : Nat) : Prop := (1 ≤ s → f p i s = (p * 167 + i * 13 + s + 1) % 256) ∧ (s = 0 → f p i s = (p * 167 + i * 13) % 256)

theorem exp81_gold_sound : ∀ (p i s : Nat), Pre p i s → Post_gold bootMeasureExtend p i s := by
  intro p i s hpre
  simp only [bootMeasureExtend, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases p)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat) (p i s : Nat), Pre p i s → Post_gold g p i s → g p i s = bootMeasureExtend p i s := by
  intro g p i s hpre hpost
  simp only [bootMeasureExtend, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g p i s <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat) (p i s : Nat), Pre p i s → (Post_gold g p i s ↔ Post_rewrite g p i s) := by
  intro g p i s hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat) (p i s : Nat), Pre p i s → Post_gold g p i s → Post_weak g p i s := by
  intro g p i s hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (p i s : Nat), Pre p i s → Post_weak f_bug p i s := by
  intro p i s hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases p)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 1 2 ∧ f_bug 1 1 2 ≠ bootMeasureExtend 1 1 2 := by
  dsimp only [Pre, f_bug, bootMeasureExtend]
  decide

theorem exp81_unsound_cex : Pre 1 1 1 ∧ ¬ Post_unsound bootMeasureExtend 1 1 1 := by
  dsimp only [Pre, Post_unsound, bootMeasureExtend]
  decide

theorem exp81_diff_0 : bootMeasureExtend 0 0 0 = 0 := by decide
theorem exp81_diff_1 : bootMeasureExtend 1 1 1 = 181 := by decide
theorem exp81_diff_2 : bootMeasureExtend 2 2 2 = 106 := by decide
theorem exp81_diff_3 : bootMeasureExtend 3 3 3 = 31 := by decide
theorem exp81_diff_4 : bootMeasureExtend 5 5 5 = 137 := by decide
theorem exp81_diff_5 : bootMeasureExtend 100 100 100 = 180 := by decide
theorem exp81_diff_6 : bootMeasureExtend 0 0 0 = 0 := by decide
theorem exp81_diff_7 : bootMeasureExtend 1 1 1 = 181 := by decide
theorem exp81_diff_8 : bootMeasureExtend 2 2 2 = 106 := by decide
theorem exp81_diff_9 : bootMeasureExtend 3 3 3 = 31 := by decide
theorem exp81_diff_10 : bootMeasureExtend 2811 2037 1198 = 220 := by decide
theorem exp81_diff_11 : bootMeasureExtend 2708 3684 1704 = 72 := by decide
theorem exp81_diff_12 : bootMeasureExtend 2155 3878 1441 = 92 := by decide
theorem exp81_diff_13 : bootMeasureExtend 4979 3046 3792 = 131 := by decide
theorem exp81_diff_14 : bootMeasureExtend 3643 2150 204 = 119 := by decide
theorem exp81_diff_15 : bootMeasureExtend 4767 958 2267 = 58 := by decide
theorem exp81_diff_16 : bootMeasureExtend 4965 2175 4805 = 27 := by decide
theorem exp81_diff_17 : bootMeasureExtend 566 4483 934 = 135 := by decide
theorem exp81_diff_18 : bootMeasureExtend 454 4274 3151 = 131 := by decide
theorem exp81_diff_19 : bootMeasureExtend 760 1476 579 = 255 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
