-- Experiment 81 Task 32: os_embedded_set_real__my_threadx_timer_should_fire (os_embedded)
def threadxTimerShouldFire (nowTick expiryTick : Nat) (active : Bool) : Bool := active && decide (expiryTick ≤ nowTick)

def f_bug (now exp : Nat) (act : Bool) := act && decide (exp + 5 ≤ now)

def Pre (now exp : Nat) (act : Bool) : Prop := True
def Post_gold (f : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool) : Prop := (act = true ∧ exp ≤ now → f now exp act = true) ∧ (act = false ∨ now + 1 ≤ exp → f now exp act = false)
def Post_rewrite (f : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool) : Prop := (now + 1 ≤ exp ∨ act = false → f now exp act = false) ∧ (exp ≤ now ∧ act = true → f now exp act = true)
def Post_weak (f : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool) : Prop := (now + 1 ≤ exp ∨ act = false → f now exp act = false) ∧ (act = true ∧ exp + 5 ≤ now → f now exp act = true)
def Post_unsound (f : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool) : Prop := (now + 1 ≤ exp ∨ act = false → f now exp act = false) ∧ (act = true ∧ exp ≤ now + 1 → f now exp act = true)

theorem exp81_gold_sound : ∀ (now exp : Nat) (act : Bool), Pre now exp act → Post_gold threadxTimerShouldFire now exp act := by
  intro now exp act hpre
  simp only [threadxTimerShouldFire, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases now)
    all_goals (try cases act)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool), Pre now exp act → Post_gold g now exp act → g now exp act = threadxTimerShouldFire now exp act := by
  intro g now exp act hpre hpost
  simp only [threadxTimerShouldFire, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g now exp act <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool), Pre now exp act → (Post_gold g now exp act ↔ Post_rewrite g now exp act) := by
  intro g now exp act hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool → Bool) (now exp : Nat) (act : Bool), Pre now exp act → Post_gold g now exp act → Post_weak g now exp act := by
  intro g now exp act hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (now exp : Nat) (act : Bool), Pre now exp act → Post_weak f_bug now exp act := by
  intro now exp act hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases now)
    all_goals (try cases act)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 10 10 true ∧ f_bug 10 10 true ≠ threadxTimerShouldFire 10 10 true := by
  dsimp only [Pre, f_bug, threadxTimerShouldFire]
  decide

theorem exp81_unsound_cex : Pre 9 10 true ∧ ¬ Post_unsound threadxTimerShouldFire 9 10 true := by
  dsimp only [Pre, Post_unsound, threadxTimerShouldFire]
  decide

theorem exp81_diff_0 : threadxTimerShouldFire 0 0 false = false := by decide
theorem exp81_diff_1 : threadxTimerShouldFire 1 1 true = true := by decide
theorem exp81_diff_2 : threadxTimerShouldFire 2 2 false = false := by decide
theorem exp81_diff_3 : threadxTimerShouldFire 3 3 true = true := by decide
theorem exp81_diff_4 : threadxTimerShouldFire 5 5 false = false := by decide
theorem exp81_diff_5 : threadxTimerShouldFire 9 9 true = true := by decide
theorem exp81_diff_6 : threadxTimerShouldFire 10 10 false = false := by decide
theorem exp81_diff_7 : threadxTimerShouldFire 13 13 true = true := by decide
theorem exp81_diff_8 : threadxTimerShouldFire 32 32 false = false := by decide
theorem exp81_diff_9 : threadxTimerShouldFire 34 34 true = true := by decide
theorem exp81_diff_10 : threadxTimerShouldFire 64 64 false = false := by decide
theorem exp81_diff_11 : threadxTimerShouldFire 65 65 false = false := by decide
theorem exp81_diff_12 : threadxTimerShouldFire 92 92 true = true := by decide
theorem exp81_diff_13 : threadxTimerShouldFire 10 56 false = false := by decide
theorem exp81_diff_14 : threadxTimerShouldFire 48 31 false = false := by decide
theorem exp81_diff_15 : threadxTimerShouldFire 4 29 true = false := by decide
theorem exp81_diff_16 : threadxTimerShouldFire 32 72 true = false := by decide
theorem exp81_diff_17 : threadxTimerShouldFire 46 22 false = false := by decide
theorem exp81_diff_18 : threadxTimerShouldFire 89 25 true = true := by decide
theorem exp81_diff_19 : threadxTimerShouldFire 42 48 true = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
