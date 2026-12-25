-- Experiment 81 Task 30: memory_bugs_set_synthetic__my_memcpy_bounds (memory_bugs)
def memcpyBounds (dstLen srcLen n : Nat) : Bool := decide (n ≤ dstLen ∧ n ≤ srcLen)

def f_bug (d s n : Nat) := decide (n + 5 ≤ d ∧ n + 5 ≤ s)

def Pre (d s n : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat → Bool) (d s n : Nat) : Prop := (n ≤ d ∧ n ≤ s → f d s n = true) ∧ (d + 1 ≤ n ∨ s + 1 ≤ n → f d s n = false)
def Post_rewrite (f : Nat → Nat → Nat → Bool) (d s n : Nat) : Prop := (s + 1 ≤ n ∨ d + 1 ≤ n → f d s n = false) ∧ (n ≤ s ∧ n ≤ d → f d s n = true)
def Post_weak (f : Nat → Nat → Nat → Bool) (d s n : Nat) : Prop := (s + 1 ≤ n ∨ d + 1 ≤ n → f d s n = false) ∧ (n + 5 ≤ d ∧ n + 5 ≤ s → f d s n = true)
def Post_unsound (f : Nat → Nat → Nat → Bool) (d s n : Nat) : Prop := (s + 1 ≤ n ∨ d + 1 ≤ n → f d s n = false) ∧ (n ≤ d + 1 ∧ n ≤ s → f d s n = true)

theorem exp81_gold_sound : ∀ (d s n : Nat), Pre d s n → Post_gold memcpyBounds d s n := by
  intro d s n hpre
  simp only [memcpyBounds, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases d)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Bool) (d s n : Nat), Pre d s n → Post_gold g d s n → g d s n = memcpyBounds d s n := by
  intro g d s n hpre hpost
  simp only [memcpyBounds, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g d s n <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Bool) (d s n : Nat), Pre d s n → (Post_gold g d s n ↔ Post_rewrite g d s n) := by
  intro g d s n hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Bool) (d s n : Nat), Pre d s n → Post_gold g d s n → Post_weak g d s n := by
  intro g d s n hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (d s n : Nat), Pre d s n → Post_weak f_bug d s n := by
  intro d s n hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases d)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 5 5 3 ∧ f_bug 5 5 3 ≠ memcpyBounds 5 5 3 := by
  dsimp only [Pre, f_bug, memcpyBounds]
  decide

theorem exp81_unsound_cex : Pre 5 6 6 ∧ ¬ Post_unsound memcpyBounds 5 6 6 := by
  dsimp only [Pre, Post_unsound, memcpyBounds]
  decide

theorem exp81_diff_0 : memcpyBounds 0 0 0 = true := by decide
theorem exp81_diff_1 : memcpyBounds 1 1 1 = true := by decide
theorem exp81_diff_2 : memcpyBounds 2 2 2 = true := by decide
theorem exp81_diff_3 : memcpyBounds 3 3 3 = true := by decide
theorem exp81_diff_4 : memcpyBounds 5 5 5 = true := by decide
theorem exp81_diff_5 : memcpyBounds 9 9 9 = true := by decide
theorem exp81_diff_6 : memcpyBounds 10 10 10 = true := by decide
theorem exp81_diff_7 : memcpyBounds 13 13 13 = true := by decide
theorem exp81_diff_8 : memcpyBounds 32 32 32 = true := by decide
theorem exp81_diff_9 : memcpyBounds 34 34 34 = true := by decide
theorem exp81_diff_10 : memcpyBounds 64 64 64 = true := by decide
theorem exp81_diff_11 : memcpyBounds 65 65 65 = true := by decide
theorem exp81_diff_12 : memcpyBounds 92 92 92 = true := by decide
theorem exp81_diff_13 : memcpyBounds 57 48 86 = false := by decide
theorem exp81_diff_14 : memcpyBounds 43 71 16 = true := by decide
theorem exp81_diff_15 : memcpyBounds 74 94 51 = true := by decide
theorem exp81_diff_16 : memcpyBounds 62 51 97 = false := by decide
theorem exp81_diff_17 : memcpyBounds 5 64 27 = false := by decide
theorem exp81_diff_18 : memcpyBounds 50 24 26 = false := by decide
theorem exp81_diff_19 : memcpyBounds 19 90 31 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
