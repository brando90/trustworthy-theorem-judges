-- Experiment 81 Task 5: compilers_set_synthetic__my_write_enable_gate (compilers)
def writeEnableGate (oldval newval : Nat) (enabled : Bool) : Nat := if enabled then newval else oldval

def f_bug (o n : Nat) (e : Bool) := if e && decide (5 ≤ n) then n else o

def Pre (o n : Nat) (e : Bool) : Prop := True
def Post_gold (f : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool) : Prop := (e = true → f o n e = n) ∧ (e = false → f o n e = o)
def Post_rewrite (f : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool) : Prop := (e = false → f o n e = o) ∧ (e = true → f o n e = n)
def Post_weak (f : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool) : Prop := (e = false → f o n e = o) ∧ (e = true ∧ 5 ≤ n → f o n e = n)
def Post_unsound (f : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool) : Prop := (e = false → f o n e = o) ∧ (e = true → f o n e = n + 1)

theorem exp81_gold_sound : ∀ (o n : Nat) (e : Bool), Pre o n e → Post_gold writeEnableGate o n e := by
  intro o n e hpre
  simp only [writeEnableGate, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases o)
    all_goals (try cases e)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool), Pre o n e → Post_gold g o n e → g o n e = writeEnableGate o n e := by
  intro g o n e hpre hpost
  simp only [writeEnableGate, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g o n e <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool), Pre o n e → (Post_gold g o n e ↔ Post_rewrite g o n e) := by
  intro g o n e hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool → Nat) (o n : Nat) (e : Bool), Pre o n e → Post_gold g o n e → Post_weak g o n e := by
  intro g o n e hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (o n : Nat) (e : Bool), Pre o n e → Post_weak f_bug o n e := by
  intro o n e hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases o)
    all_goals (try cases e)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 7 2 true ∧ f_bug 7 2 true ≠ writeEnableGate 7 2 true := by
  dsimp only [Pre, f_bug, writeEnableGate]
  decide

theorem exp81_unsound_cex : Pre 0 1 true ∧ ¬ Post_unsound writeEnableGate 0 1 true := by
  dsimp only [Pre, Post_unsound, writeEnableGate]
  decide

theorem exp81_diff_0 : writeEnableGate 0 0 false = 0 := by decide
theorem exp81_diff_1 : writeEnableGate 1 1 true = 1 := by decide
theorem exp81_diff_2 : writeEnableGate 2 2 false = 2 := by decide
theorem exp81_diff_3 : writeEnableGate 3 3 true = 3 := by decide
theorem exp81_diff_4 : writeEnableGate 5 5 false = 5 := by decide
theorem exp81_diff_5 : writeEnableGate 9 9 true = 9 := by decide
theorem exp81_diff_6 : writeEnableGate 10 10 false = 10 := by decide
theorem exp81_diff_7 : writeEnableGate 13 13 true = 13 := by decide
theorem exp81_diff_8 : writeEnableGate 32 32 true = 32 := by decide
theorem exp81_diff_9 : writeEnableGate 34 34 true = 34 := by decide
theorem exp81_diff_10 : writeEnableGate 64 64 false = 64 := by decide
theorem exp81_diff_11 : writeEnableGate 65 65 false = 65 := by decide
theorem exp81_diff_12 : writeEnableGate 92 92 true = 92 := by decide
theorem exp81_diff_13 : writeEnableGate 36 64 false = 36 := by decide
theorem exp81_diff_14 : writeEnableGate 6 95 false = 6 := by decide
theorem exp81_diff_15 : writeEnableGate 6 42 false = 6 := by decide
theorem exp81_diff_16 : writeEnableGate 36 93 true = 93 := by decide
theorem exp81_diff_17 : writeEnableGate 52 36 true = 36 := by decide
theorem exp81_diff_18 : writeEnableGate 44 69 true = 69 := by decide
theorem exp81_diff_19 : writeEnableGate 81 89 true = 89 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
