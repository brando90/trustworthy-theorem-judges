-- Experiment 81 Task 20: gov_cert_set_synthetic__my_round_half_even_cents (gov_cert)
def roundHalfEvenCents (wholeCents halfFlag : Nat) : Nat := if halfFlag == 0 || wholeCents % 2 == 0 then wholeCents else wholeCents + 1

def f_bug (w h : Nat) := if 5 ≤ h && w % 2 == 1 then w + 1 else w

def Pre (w h : Nat) : Prop := w ≤ 1000000 ∧ h ≤ 1000000
def Post_gold (f : Nat → Nat → Nat) (w h : Nat) : Prop := (h = 0 ∨ w % 2 = 0 → f w h = w) ∧ (1 ≤ h ∧ w % 2 = 1 → f w h = w + 1)
def Post_rewrite (f : Nat → Nat → Nat) (w h : Nat) : Prop := (w % 2 = 1 ∧ 1 ≤ h → f w h = 1 + w) ∧ (w % 2 = 0 ∨ h = 0 → f w h = w)
def Post_weak (f : Nat → Nat → Nat) (w h : Nat) : Prop := (w % 2 = 1 ∧ 5 ≤ h → f w h = w + 1) ∧ (h = 0 ∨ w % 2 = 0 → f w h = w)
def Post_unsound (f : Nat → Nat → Nat) (w h : Nat) : Prop := (w % 2 = 1 ∧ 1 ≤ h → f w h = w + 2) ∧ (h = 0 ∨ w % 2 = 0 → f w h = w)

theorem exp81_gold_sound : ∀ (w h : Nat), Pre w h → Post_gold roundHalfEvenCents w h := by
  intro w h hpre
  simp only [roundHalfEvenCents, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases w)
    all_goals (try cases h)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat) (w h : Nat), Pre w h → Post_gold g w h → g w h = roundHalfEvenCents w h := by
  intro g w h hpre hpost
  simp only [roundHalfEvenCents, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g w h <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat) (w h : Nat), Pre w h → (Post_gold g w h ↔ Post_rewrite g w h) := by
  intro g w h hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat) (w h : Nat), Pre w h → Post_gold g w h → Post_weak g w h := by
  intro g w h hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (w h : Nat), Pre w h → Post_weak f_bug w h := by
  intro w h hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases w)
    all_goals (try cases h)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 3 1 ∧ f_bug 3 1 ≠ roundHalfEvenCents 3 1 := by
  dsimp only [Pre, f_bug, roundHalfEvenCents]
  decide

theorem exp81_unsound_cex : Pre 3 1 ∧ ¬ Post_unsound roundHalfEvenCents 3 1 := by
  dsimp only [Pre, Post_unsound, roundHalfEvenCents]
  decide

theorem exp81_diff_0 : roundHalfEvenCents 0 0 = 0 := by decide
theorem exp81_diff_1 : roundHalfEvenCents 1 1 = 2 := by decide
theorem exp81_diff_2 : roundHalfEvenCents 2 2 = 2 := by decide
theorem exp81_diff_3 : roundHalfEvenCents 3 3 = 4 := by decide
theorem exp81_diff_4 : roundHalfEvenCents 5 5 = 6 := by decide
theorem exp81_diff_5 : roundHalfEvenCents 100 100 = 100 := by decide
theorem exp81_diff_6 : roundHalfEvenCents 0 0 = 0 := by decide
theorem exp81_diff_7 : roundHalfEvenCents 1 1 = 2 := by decide
theorem exp81_diff_8 : roundHalfEvenCents 2 2 = 2 := by decide
theorem exp81_diff_9 : roundHalfEvenCents 3 3 = 4 := by decide
theorem exp81_diff_10 : roundHalfEvenCents 4397 1433 = 4398 := by decide
theorem exp81_diff_11 : roundHalfEvenCents 3723 4264 = 3724 := by decide
theorem exp81_diff_12 : roundHalfEvenCents 3133 3685 = 3134 := by decide
theorem exp81_diff_13 : roundHalfEvenCents 1603 415 = 1604 := by decide
theorem exp81_diff_14 : roundHalfEvenCents 3428 300 = 3428 := by decide
theorem exp81_diff_15 : roundHalfEvenCents 1955 4608 = 1956 := by decide
theorem exp81_diff_16 : roundHalfEvenCents 163 412 = 164 := by decide
theorem exp81_diff_17 : roundHalfEvenCents 409 1291 = 410 := by decide
theorem exp81_diff_18 : roundHalfEvenCents 3382 3488 = 3382 := by decide
theorem exp81_diff_19 : roundHalfEvenCents 540 4467 = 540 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
