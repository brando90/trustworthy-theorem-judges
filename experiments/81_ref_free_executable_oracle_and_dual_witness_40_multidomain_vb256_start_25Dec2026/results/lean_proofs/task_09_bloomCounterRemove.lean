-- Experiment 81 Task 9: concurrent_set_synthetic__my_bloom_counter_remove (concurrent)
def bloomCounterRemove (count : Nat) : Nat := if 1 ≤ count then count - 1 else 0

def f_bug (c : Nat) := if 5 ≤ c then c - 1 else 0

def Pre (c : Nat) : Prop := True
def Post_gold (f : Nat → Nat) (c : Nat) : Prop := (c = 0 → f c = 0) ∧ (1 ≤ c → f c + 1 = c)
def Post_rewrite (f : Nat → Nat) (c : Nat) : Prop := (1 ≤ c → 1 + f c = c) ∧ (c = 0 → f c = 0)
def Post_weak (f : Nat → Nat) (c : Nat) : Prop := (5 ≤ c → f c + 1 = c) ∧ (c = 0 → f c = 0)
def Post_unsound (f : Nat → Nat) (c : Nat) : Prop := (1 ≤ c → f c + 2 = c) ∧ (c = 0 → f c = 0)

theorem exp81_gold_sound : ∀ (c : Nat), Pre c → Post_gold bloomCounterRemove c := by
  intro c hpre
  simp only [bloomCounterRemove, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases c)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat) (c : Nat), Pre c → Post_gold g c → g c = bloomCounterRemove c := by
  intro g c hpre hpost
  simp only [bloomCounterRemove, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g c <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat) (c : Nat), Pre c → (Post_gold g c ↔ Post_rewrite g c) := by
  intro g c hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat) (c : Nat), Pre c → Post_gold g c → Post_weak g c := by
  intro g c hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (c : Nat), Pre c → Post_weak f_bug c := by
  intro c hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases c)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 2 ∧ f_bug 2 ≠ bloomCounterRemove 2 := by
  dsimp only [Pre, f_bug, bloomCounterRemove]
  decide

theorem exp81_unsound_cex : Pre 1 ∧ ¬ Post_unsound bloomCounterRemove 1 := by
  dsimp only [Pre, Post_unsound, bloomCounterRemove]
  decide

theorem exp81_diff_0 : bloomCounterRemove 0 = 0 := by decide
theorem exp81_diff_1 : bloomCounterRemove 1 = 0 := by decide
theorem exp81_diff_2 : bloomCounterRemove 2 = 1 := by decide
theorem exp81_diff_3 : bloomCounterRemove 3 = 2 := by decide
theorem exp81_diff_4 : bloomCounterRemove 5 = 4 := by decide
theorem exp81_diff_5 : bloomCounterRemove 9 = 8 := by decide
theorem exp81_diff_6 : bloomCounterRemove 10 = 9 := by decide
theorem exp81_diff_7 : bloomCounterRemove 13 = 12 := by decide
theorem exp81_diff_8 : bloomCounterRemove 32 = 31 := by decide
theorem exp81_diff_9 : bloomCounterRemove 34 = 33 := by decide
theorem exp81_diff_10 : bloomCounterRemove 64 = 63 := by decide
theorem exp81_diff_11 : bloomCounterRemove 65 = 64 := by decide
theorem exp81_diff_12 : bloomCounterRemove 92 = 91 := by decide
theorem exp81_diff_13 : bloomCounterRemove 43 = 42 := by decide
theorem exp81_diff_14 : bloomCounterRemove 72 = 71 := by decide
theorem exp81_diff_15 : bloomCounterRemove 12 = 11 := by decide
theorem exp81_diff_16 : bloomCounterRemove 38 = 37 := by decide
theorem exp81_diff_17 : bloomCounterRemove 59 = 58 := by decide
theorem exp81_diff_18 : bloomCounterRemove 44 = 43 := by decide
theorem exp81_diff_19 : bloomCounterRemove 1 = 0 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
