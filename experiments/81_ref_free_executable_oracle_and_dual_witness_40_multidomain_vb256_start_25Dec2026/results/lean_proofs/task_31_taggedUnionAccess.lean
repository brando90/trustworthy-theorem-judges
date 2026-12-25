-- Experiment 81 Task 31: memory_bugs_set_synthetic__my_tagged_union_access (memory_bugs)
def taggedUnionAccess (actualTag expectedTag : Nat) : Bool := decide (actualTag = expectedTag)

def f_bug (a e : Nat) := decide (a < e + 5 ∧ e < a + 5)

def Pre (a e : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Bool) (a e : Nat) : Prop := (a = e → f a e = true) ∧ (a + 1 ≤ e ∨ e + 1 ≤ a → f a e = false)
def Post_rewrite (f : Nat → Nat → Bool) (a e : Nat) : Prop := (e + 1 ≤ a ∨ a + 1 ≤ e → f a e = false) ∧ (e = a → f a e = true)
def Post_weak (f : Nat → Nat → Bool) (a e : Nat) : Prop := (e + 5 ≤ a ∨ a + 5 ≤ e → f a e = false) ∧ (a = e → f a e = true)
def Post_unsound (f : Nat → Nat → Bool) (a e : Nat) : Prop := (e + 1 ≤ a ∨ a + 1 ≤ e → f a e = false) ∧ (a ≤ e → f a e = true)

theorem exp81_gold_sound : ∀ (a e : Nat), Pre a e → Post_gold taggedUnionAccess a e := by
  intro a e hpre
  simp only [taggedUnionAccess, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases e)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool) (a e : Nat), Pre a e → Post_gold g a e → g a e = taggedUnionAccess a e := by
  intro g a e hpre hpost
  simp only [taggedUnionAccess, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g a e <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool) (a e : Nat), Pre a e → (Post_gold g a e ↔ Post_rewrite g a e) := by
  intro g a e hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool) (a e : Nat), Pre a e → Post_gold g a e → Post_weak g a e := by
  intro g a e hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (a e : Nat), Pre a e → Post_weak f_bug a e := by
  intro a e hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases a)
    all_goals (try cases e)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 2 ∧ f_bug 1 2 ≠ taggedUnionAccess 1 2 := by
  dsimp only [Pre, f_bug, taggedUnionAccess]
  decide

theorem exp81_unsound_cex : Pre 1 2 ∧ ¬ Post_unsound taggedUnionAccess 1 2 := by
  dsimp only [Pre, Post_unsound, taggedUnionAccess]
  decide

theorem exp81_diff_0 : taggedUnionAccess 0 0 = true := by decide
theorem exp81_diff_1 : taggedUnionAccess 1 1 = true := by decide
theorem exp81_diff_2 : taggedUnionAccess 2 2 = true := by decide
theorem exp81_diff_3 : taggedUnionAccess 3 3 = true := by decide
theorem exp81_diff_4 : taggedUnionAccess 5 5 = true := by decide
theorem exp81_diff_5 : taggedUnionAccess 9 9 = true := by decide
theorem exp81_diff_6 : taggedUnionAccess 10 10 = true := by decide
theorem exp81_diff_7 : taggedUnionAccess 13 13 = true := by decide
theorem exp81_diff_8 : taggedUnionAccess 32 32 = true := by decide
theorem exp81_diff_9 : taggedUnionAccess 34 34 = true := by decide
theorem exp81_diff_10 : taggedUnionAccess 64 64 = true := by decide
theorem exp81_diff_11 : taggedUnionAccess 65 65 = true := by decide
theorem exp81_diff_12 : taggedUnionAccess 92 92 = true := by decide
theorem exp81_diff_13 : taggedUnionAccess 52 49 = false := by decide
theorem exp81_diff_14 : taggedUnionAccess 68 7 = false := by decide
theorem exp81_diff_15 : taggedUnionAccess 28 41 = false := by decide
theorem exp81_diff_16 : taggedUnionAccess 25 91 = false := by decide
theorem exp81_diff_17 : taggedUnionAccess 59 53 = false := by decide
theorem exp81_diff_18 : taggedUnionAccess 23 45 = false := by decide
theorem exp81_diff_19 : taggedUnionAccess 24 99 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
