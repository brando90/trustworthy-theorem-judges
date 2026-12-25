-- Experiment 81 Task 36: regulated_set_synthetic__my_vehicle_speed_request_ok (regulated)
def vehicleSpeedRequestOk (desired roadLimit sysLimit : Nat) : Bool := decide (desired ≤ roadLimit ∧ desired ≤ sysLimit)

def f_bug (d r s : Nat) := decide (d + 5 ≤ r ∧ d + 5 ≤ s)

def Pre (d r s : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat → Bool) (d r s : Nat) : Prop := (d ≤ r ∧ d ≤ s → f d r s = true) ∧ (r + 1 ≤ d ∨ s + 1 ≤ d → f d r s = false)
def Post_rewrite (f : Nat → Nat → Nat → Bool) (d r s : Nat) : Prop := (s + 1 ≤ d ∨ r + 1 ≤ d → f d r s = false) ∧ (d ≤ s ∧ d ≤ r → f d r s = true)
def Post_weak (f : Nat → Nat → Nat → Bool) (d r s : Nat) : Prop := (s + 1 ≤ d ∨ r + 1 ≤ d → f d r s = false) ∧ (d + 5 ≤ r ∧ d + 5 ≤ s → f d r s = true)
def Post_unsound (f : Nat → Nat → Nat → Bool) (d r s : Nat) : Prop := (s + 1 ≤ d ∨ r + 1 ≤ d → f d r s = false) ∧ (d ≤ r + 1 ∧ d ≤ s → f d r s = true)

theorem exp81_gold_sound : ∀ (d r s : Nat), Pre d r s → Post_gold vehicleSpeedRequestOk d r s := by
  intro d r s hpre
  simp only [vehicleSpeedRequestOk, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases d)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Bool) (d r s : Nat), Pre d r s → Post_gold g d r s → g d r s = vehicleSpeedRequestOk d r s := by
  intro g d r s hpre hpost
  simp only [vehicleSpeedRequestOk, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g d r s <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Bool) (d r s : Nat), Pre d r s → (Post_gold g d r s ↔ Post_rewrite g d r s) := by
  intro g d r s hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Bool) (d r s : Nat), Pre d r s → Post_gold g d r s → Post_weak g d r s := by
  intro g d r s hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (d r s : Nat), Pre d r s → Post_weak f_bug d r s := by
  intro d r s hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases d)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 50 50 60 ∧ f_bug 50 50 60 ≠ vehicleSpeedRequestOk 50 50 60 := by
  dsimp only [Pre, f_bug, vehicleSpeedRequestOk]
  decide

theorem exp81_unsound_cex : Pre 51 50 60 ∧ ¬ Post_unsound vehicleSpeedRequestOk 51 50 60 := by
  dsimp only [Pre, Post_unsound, vehicleSpeedRequestOk]
  decide

theorem exp81_diff_0 : vehicleSpeedRequestOk 0 0 0 = true := by decide
theorem exp81_diff_1 : vehicleSpeedRequestOk 1 1 1 = true := by decide
theorem exp81_diff_2 : vehicleSpeedRequestOk 2 2 2 = true := by decide
theorem exp81_diff_3 : vehicleSpeedRequestOk 3 3 3 = true := by decide
theorem exp81_diff_4 : vehicleSpeedRequestOk 5 5 5 = true := by decide
theorem exp81_diff_5 : vehicleSpeedRequestOk 9 9 9 = true := by decide
theorem exp81_diff_6 : vehicleSpeedRequestOk 10 10 10 = true := by decide
theorem exp81_diff_7 : vehicleSpeedRequestOk 13 13 13 = true := by decide
theorem exp81_diff_8 : vehicleSpeedRequestOk 32 32 32 = true := by decide
theorem exp81_diff_9 : vehicleSpeedRequestOk 34 34 34 = true := by decide
theorem exp81_diff_10 : vehicleSpeedRequestOk 64 64 64 = true := by decide
theorem exp81_diff_11 : vehicleSpeedRequestOk 65 65 65 = true := by decide
theorem exp81_diff_12 : vehicleSpeedRequestOk 92 92 92 = true := by decide
theorem exp81_diff_13 : vehicleSpeedRequestOk 43 25 48 = false := by decide
theorem exp81_diff_14 : vehicleSpeedRequestOk 47 66 66 = true := by decide
theorem exp81_diff_15 : vehicleSpeedRequestOk 17 64 5 = false := by decide
theorem exp81_diff_16 : vehicleSpeedRequestOk 98 82 13 = false := by decide
theorem exp81_diff_17 : vehicleSpeedRequestOk 30 30 62 = true := by decide
theorem exp81_diff_18 : vehicleSpeedRequestOk 50 79 58 = true := by decide
theorem exp81_diff_19 : vehicleSpeedRequestOk 27 18 31 = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
