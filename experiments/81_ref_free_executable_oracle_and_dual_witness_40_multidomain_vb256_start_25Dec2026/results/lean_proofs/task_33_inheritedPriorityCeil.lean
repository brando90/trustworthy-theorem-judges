-- Experiment 81 Task 33: os_embedded_set_synthetic__my_inherited_priority_ceil (os_embedded)
def inheritedPriorityCeil (holderPri waiterPri : Nat) : Nat := if holderPri ≤ waiterPri then holderPri else waiterPri

def f_bug (h w : Nat) := if w + 5 ≤ h then w else h

def Pre (h w : Nat) : Prop := 1 ≤ h ∧ 1 ≤ w
def Post_gold (f : Nat → Nat → Nat) (h w : Nat) : Prop := (h ≤ w → f h w = h) ∧ (w + 1 ≤ h → f h w = w)
def Post_rewrite (f : Nat → Nat → Nat) (h w : Nat) : Prop := (1 + w ≤ h → f h w = w) ∧ (h ≤ w → f h w = h)
def Post_weak (f : Nat → Nat → Nat) (h w : Nat) : Prop := (w + 5 ≤ h → f h w = w) ∧ (h ≤ w → f h w = h)
def Post_unsound (f : Nat → Nat → Nat) (h w : Nat) : Prop := (w + 1 ≤ h → f h w = w) ∧ (h ≤ w + 2 → f h w = h)

theorem exp81_gold_sound : ∀ (h w : Nat), Pre h w → Post_gold inheritedPriorityCeil h w := by
  intro h w hpre
  simp only [inheritedPriorityCeil, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases h)
    all_goals (try cases w)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat) (h w : Nat), Pre h w → Post_gold g h w → g h w = inheritedPriorityCeil h w := by
  intro g h w hpre hpost
  simp only [inheritedPriorityCeil, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g h w <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat) (h w : Nat), Pre h w → (Post_gold g h w ↔ Post_rewrite g h w) := by
  intro g h w hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat) (h w : Nat), Pre h w → Post_gold g h w → Post_weak g h w := by
  intro g h w hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (h w : Nat), Pre h w → Post_weak f_bug h w := by
  intro h w hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases h)
    all_goals (try cases w)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 3 1 ∧ f_bug 3 1 ≠ inheritedPriorityCeil 3 1 := by
  dsimp only [Pre, f_bug, inheritedPriorityCeil]
  decide

theorem exp81_unsound_cex : Pre 2 1 ∧ ¬ Post_unsound inheritedPriorityCeil 2 1 := by
  dsimp only [Pre, Post_unsound, inheritedPriorityCeil]
  decide

theorem exp81_diff_0 : inheritedPriorityCeil 1 1 = 1 := by decide
theorem exp81_diff_1 : inheritedPriorityCeil 2 2 = 2 := by decide
theorem exp81_diff_2 : inheritedPriorityCeil 5 5 = 5 := by decide
theorem exp81_diff_3 : inheritedPriorityCeil 10 10 = 10 := by decide
theorem exp81_diff_4 : inheritedPriorityCeil 1 1 = 1 := by decide
theorem exp81_diff_5 : inheritedPriorityCeil 2 2 = 2 := by decide
theorem exp81_diff_6 : inheritedPriorityCeil 5 5 = 5 := by decide
theorem exp81_diff_7 : inheritedPriorityCeil 10 10 = 10 := by decide
theorem exp81_diff_8 : inheritedPriorityCeil 11 9 = 9 := by decide
theorem exp81_diff_9 : inheritedPriorityCeil 25 36 = 25 := by decide
theorem exp81_diff_10 : inheritedPriorityCeil 41 18 = 18 := by decide
theorem exp81_diff_11 : inheritedPriorityCeil 6 21 = 6 := by decide
theorem exp81_diff_12 : inheritedPriorityCeil 27 46 = 27 := by decide
theorem exp81_diff_13 : inheritedPriorityCeil 25 6 = 6 := by decide
theorem exp81_diff_14 : inheritedPriorityCeil 32 3 = 3 := by decide
theorem exp81_diff_15 : inheritedPriorityCeil 6 30 = 6 := by decide
theorem exp81_diff_16 : inheritedPriorityCeil 36 34 = 34 := by decide
theorem exp81_diff_17 : inheritedPriorityCeil 4 28 = 4 := by decide
theorem exp81_diff_18 : inheritedPriorityCeil 13 36 = 13 := by decide
theorem exp81_diff_19 : inheritedPriorityCeil 31 19 = 19 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
