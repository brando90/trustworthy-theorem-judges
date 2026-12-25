-- Experiment 81 Task 34: os_embedded_set_synthetic__my_mutex_can_lock (os_embedded)
def mutexCanLock (owner tid : Nat) : Bool := decide (owner = 0 ∧ 1 ≤ tid)

def f_bug (o t : Nat) := decide (o = 0 ∧ 5 ≤ t)

def Pre (o t : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Bool) (o t : Nat) : Prop := (o = 0 ∧ 1 ≤ t → f o t = true) ∧ (1 ≤ o ∨ t = 0 → f o t = false)
def Post_rewrite (f : Nat → Nat → Bool) (o t : Nat) : Prop := (t = 0 ∨ 1 ≤ o → f o t = false) ∧ (1 ≤ t ∧ o = 0 → f o t = true)
def Post_weak (f : Nat → Nat → Bool) (o t : Nat) : Prop := (t = 0 ∨ 1 ≤ o → f o t = false) ∧ (o = 0 ∧ 5 ≤ t → f o t = true)
def Post_unsound (f : Nat → Nat → Bool) (o t : Nat) : Prop := (t = 0 ∨ 1 ≤ o → f o t = false) ∧ (o = 0 ∧ 0 ≤ t → f o t = true)

theorem exp81_gold_sound : ∀ (o t : Nat), Pre o t → Post_gold mutexCanLock o t := by
  intro o t hpre
  simp only [mutexCanLock, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases o)
    all_goals (try cases t)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool) (o t : Nat), Pre o t → Post_gold g o t → g o t = mutexCanLock o t := by
  intro g o t hpre hpost
  simp only [mutexCanLock, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g o t <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool) (o t : Nat), Pre o t → (Post_gold g o t ↔ Post_rewrite g o t) := by
  intro g o t hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool) (o t : Nat), Pre o t → Post_gold g o t → Post_weak g o t := by
  intro g o t hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (o t : Nat), Pre o t → Post_weak f_bug o t := by
  intro o t hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases o)
    all_goals (try cases t)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 0 1 ∧ f_bug 0 1 ≠ mutexCanLock 0 1 := by
  dsimp only [Pre, f_bug, mutexCanLock]
  decide

theorem exp81_unsound_cex : Pre 0 0 ∧ ¬ Post_unsound mutexCanLock 0 0 := by
  dsimp only [Pre, Post_unsound, mutexCanLock]
  decide

theorem exp81_diff_0 : mutexCanLock 0 0 = false := by decide
theorem exp81_diff_1 : mutexCanLock 1 1 = false := by decide
theorem exp81_diff_2 : mutexCanLock 2 2 = false := by decide
theorem exp81_diff_3 : mutexCanLock 3 3 = false := by decide
theorem exp81_diff_4 : mutexCanLock 5 5 = false := by decide
theorem exp81_diff_5 : mutexCanLock 9 9 = false := by decide
theorem exp81_diff_6 : mutexCanLock 10 10 = false := by decide
theorem exp81_diff_7 : mutexCanLock 13 13 = false := by decide
theorem exp81_diff_8 : mutexCanLock 32 32 = false := by decide
theorem exp81_diff_9 : mutexCanLock 34 34 = false := by decide
theorem exp81_diff_10 : mutexCanLock 64 64 = false := by decide
theorem exp81_diff_11 : mutexCanLock 65 65 = false := by decide
theorem exp81_diff_12 : mutexCanLock 92 92 = false := by decide
theorem exp81_diff_13 : mutexCanLock 34 35 = false := by decide
theorem exp81_diff_14 : mutexCanLock 93 19 = false := by decide
theorem exp81_diff_15 : mutexCanLock 46 49 = false := by decide
theorem exp81_diff_16 : mutexCanLock 16 74 = false := by decide
theorem exp81_diff_17 : mutexCanLock 32 33 = false := by decide
theorem exp81_diff_18 : mutexCanLock 35 40 = false := by decide
theorem exp81_diff_19 : mutexCanLock 8 78 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
