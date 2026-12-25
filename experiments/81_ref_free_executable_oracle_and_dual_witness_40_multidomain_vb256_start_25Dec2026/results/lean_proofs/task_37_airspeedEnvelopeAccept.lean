-- Experiment 81 Task 37: regulated_set_synthetic__my_airspeed_envelope_accept (regulated)
def airspeedEnvelopeAccept (speed vMin vMax : Nat) : Bool := decide (vMin ≤ speed ∧ speed ≤ vMax)

def f_bug (s lo hi : Nat) := decide (lo + 5 ≤ s ∧ s ≤ hi)

def Pre (s lo hi : Nat) : Prop := lo ≤ hi
def Post_gold (f : Nat → Nat → Nat → Bool) (s lo hi : Nat) : Prop := (lo ≤ s ∧ s ≤ hi → f s lo hi = true) ∧ (s + 1 ≤ lo ∨ hi + 1 ≤ s → f s lo hi = false)
def Post_rewrite (f : Nat → Nat → Nat → Bool) (s lo hi : Nat) : Prop := (hi + 1 ≤ s ∨ s + 1 ≤ lo → f s lo hi = false) ∧ (s ≤ hi ∧ lo ≤ s → f s lo hi = true)
def Post_weak (f : Nat → Nat → Nat → Bool) (s lo hi : Nat) : Prop := (hi + 1 ≤ s ∨ s + 1 ≤ lo → f s lo hi = false) ∧ (lo + 5 ≤ s ∧ s ≤ hi → f s lo hi = true)
def Post_unsound (f : Nat → Nat → Nat → Bool) (s lo hi : Nat) : Prop := (hi + 1 ≤ s ∨ s + 1 ≤ lo → f s lo hi = false) ∧ (lo ≤ s ∧ s ≤ hi + 1 → f s lo hi = true)

theorem exp81_gold_sound : ∀ (s lo hi : Nat), Pre s lo hi → Post_gold airspeedEnvelopeAccept s lo hi := by
  intro s lo hi hpre
  simp only [airspeedEnvelopeAccept, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases s)
    all_goals (try cases hi)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Bool) (s lo hi : Nat), Pre s lo hi → Post_gold g s lo hi → g s lo hi = airspeedEnvelopeAccept s lo hi := by
  intro g s lo hi hpre hpost
  simp only [airspeedEnvelopeAccept, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g s lo hi <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Bool) (s lo hi : Nat), Pre s lo hi → (Post_gold g s lo hi ↔ Post_rewrite g s lo hi) := by
  intro g s lo hi hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Bool) (s lo hi : Nat), Pre s lo hi → Post_gold g s lo hi → Post_weak g s lo hi := by
  intro g s lo hi hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (s lo hi : Nat), Pre s lo hi → Post_weak f_bug s lo hi := by
  intro s lo hi hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases s)
    all_goals (try cases hi)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 10 10 20 ∧ f_bug 10 10 20 ≠ airspeedEnvelopeAccept 10 10 20 := by
  dsimp only [Pre, f_bug, airspeedEnvelopeAccept]
  decide

theorem exp81_unsound_cex : Pre 21 10 20 ∧ ¬ Post_unsound airspeedEnvelopeAccept 21 10 20 := by
  dsimp only [Pre, Post_unsound, airspeedEnvelopeAccept]
  decide

theorem exp81_diff_0 : airspeedEnvelopeAccept 0 0 0 = true := by decide
theorem exp81_diff_1 : airspeedEnvelopeAccept 5 5 5 = true := by decide
theorem exp81_diff_2 : airspeedEnvelopeAccept 10 5 10 = true := by decide
theorem exp81_diff_3 : airspeedEnvelopeAccept 21 0 20 = false := by decide
theorem exp81_diff_4 : airspeedEnvelopeAccept 0 100 100 = false := by decide
theorem exp81_diff_5 : airspeedEnvelopeAccept 0 0 0 = true := by decide
theorem exp81_diff_6 : airspeedEnvelopeAccept 5 0 5 = true := by decide
theorem exp81_diff_7 : airspeedEnvelopeAccept 11 10 10 = false := by decide
theorem exp81_diff_8 : airspeedEnvelopeAccept 0 10 20 = false := by decide
theorem exp81_diff_9 : airspeedEnvelopeAccept 0 0 100 = true := by decide
theorem exp81_diff_10 : airspeedEnvelopeAccept 28 20 30 = true := by decide
theorem exp81_diff_11 : airspeedEnvelopeAccept 26 5 99 = true := by decide
theorem exp81_diff_12 : airspeedEnvelopeAccept 17 49 66 = false := by decide
theorem exp81_diff_13 : airspeedEnvelopeAccept 12 18 37 = false := by decide
theorem exp81_diff_14 : airspeedEnvelopeAccept 2 6 36 = false := by decide
theorem exp81_diff_15 : airspeedEnvelopeAccept 24 62 84 = false := by decide
theorem exp81_diff_16 : airspeedEnvelopeAccept 24 56 73 = false := by decide
theorem exp81_diff_17 : airspeedEnvelopeAccept 14 18 31 = false := by decide
theorem exp81_diff_18 : airspeedEnvelopeAccept 91 5 81 = false := by decide
theorem exp81_diff_19 : airspeedEnvelopeAccept 27 13 56 = true := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
