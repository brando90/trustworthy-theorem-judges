-- Experiment 81 Task 12: critical_infra_set_synthetic__my_leaky_bucket_drain (critical_infra)
def leakyBucketDrain (queued capacity incoming : Nat) : Nat := if capacity + 1 ≤ queued + incoming then capacity else queued + incoming

def f_bug (q cap inc : Nat) := if q + inc + 3 ≤ cap then q + inc else cap

def Pre (q cap inc : Nat) : Prop := q ≤ cap ∧ 1 ≤ cap
def Post_gold (f : Nat → Nat → Nat → Nat) (q cap inc : Nat) : Prop := (q + inc ≤ cap → f q cap inc = q + inc) ∧ (cap + 1 ≤ q + inc → f q cap inc = cap)
def Post_rewrite (f : Nat → Nat → Nat → Nat) (q cap inc : Nat) : Prop := (1 + cap ≤ inc + q → f q cap inc = cap) ∧ (inc + q ≤ cap → f q cap inc = inc + q)
def Post_weak (f : Nat → Nat → Nat → Nat) (q cap inc : Nat) : Prop := (cap + 1 ≤ q + inc → f q cap inc = cap) ∧ (q + inc + 3 ≤ cap → f q cap inc = q + inc)
def Post_unsound (f : Nat → Nat → Nat → Nat) (q cap inc : Nat) : Prop := (cap + 1 ≤ q + inc → f q cap inc = cap) ∧ (q + inc ≤ cap → f q cap inc = cap)

theorem exp81_gold_sound : ∀ (q cap inc : Nat), Pre q cap inc → Post_gold leakyBucketDrain q cap inc := by
  intro q cap inc hpre
  simp only [leakyBucketDrain, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases q)
    all_goals (try cases inc)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat) (q cap inc : Nat), Pre q cap inc → Post_gold g q cap inc → g q cap inc = leakyBucketDrain q cap inc := by
  intro g q cap inc hpre hpost
  simp only [leakyBucketDrain, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g q cap inc <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat) (q cap inc : Nat), Pre q cap inc → (Post_gold g q cap inc ↔ Post_rewrite g q cap inc) := by
  intro g q cap inc hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat) (q cap inc : Nat), Pre q cap inc → Post_gold g q cap inc → Post_weak g q cap inc := by
  intro g q cap inc hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (q cap inc : Nat), Pre q cap inc → Post_weak f_bug q cap inc := by
  intro q cap inc hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases q)
    all_goals (try cases inc)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 3 1 ∧ f_bug 1 3 1 ≠ leakyBucketDrain 1 3 1 := by
  dsimp only [Pre, f_bug, leakyBucketDrain]
  decide

theorem exp81_unsound_cex : Pre 1 5 1 ∧ ¬ Post_unsound leakyBucketDrain 1 5 1 := by
  dsimp only [Pre, Post_unsound, leakyBucketDrain]
  decide

theorem exp81_diff_0 : leakyBucketDrain 0 1 0 = 0 := by decide
theorem exp81_diff_1 : leakyBucketDrain 3 3 1 = 3 := by decide
theorem exp81_diff_2 : leakyBucketDrain 1 5 5 = 5 := by decide
theorem exp81_diff_3 : leakyBucketDrain 0 10 10 = 10 := by decide
theorem exp81_diff_4 : leakyBucketDrain 50 50 0 = 50 := by decide
theorem exp81_diff_5 : leakyBucketDrain 1 1 1 = 1 := by decide
theorem exp81_diff_6 : leakyBucketDrain 0 3 5 = 3 := by decide
theorem exp81_diff_7 : leakyBucketDrain 5 5 10 = 5 := by decide
theorem exp81_diff_8 : leakyBucketDrain 1 10 0 = 1 := by decide
theorem exp81_diff_9 : leakyBucketDrain 0 50 1 = 1 := by decide
theorem exp81_diff_10 : leakyBucketDrain 46 49 27 = 49 := by decide
theorem exp81_diff_11 : leakyBucketDrain 13 14 15 = 14 := by decide
theorem exp81_diff_12 : leakyBucketDrain 4 5 24 = 5 := by decide
theorem exp81_diff_13 : leakyBucketDrain 28 32 29 = 32 := by decide
theorem exp81_diff_14 : leakyBucketDrain 6 41 22 = 28 := by decide
theorem exp81_diff_15 : leakyBucketDrain 2 5 28 = 5 := by decide
theorem exp81_diff_16 : leakyBucketDrain 12 22 17 = 22 := by decide
theorem exp81_diff_17 : leakyBucketDrain 2 7 3 = 5 := by decide
theorem exp81_diff_18 : leakyBucketDrain 19 50 2 = 21 := by decide
theorem exp81_diff_19 : leakyBucketDrain 11 41 29 = 40 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
