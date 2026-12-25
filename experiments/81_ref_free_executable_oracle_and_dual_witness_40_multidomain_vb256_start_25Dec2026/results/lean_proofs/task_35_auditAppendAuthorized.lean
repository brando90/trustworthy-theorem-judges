-- Experiment 81 Task 35: regulated_set_synthetic__my_audit_append_authorized (regulated)
def auditAppendAuthorized (lastTs newTs : Nat) (opOk : Bool) : Bool := opOk && decide (lastTs + 1 ≤ newTs)

def f_bug (l n : Nat) (ok : Bool) := ok && decide (l + 5 ≤ n)

def Pre (l n : Nat) (ok : Bool) : Prop := True
def Post_gold (f : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool) : Prop := (ok = true ∧ l + 1 ≤ n → f l n ok = true) ∧ (ok = false ∨ n ≤ l → f l n ok = false)
def Post_rewrite (f : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool) : Prop := (n ≤ l ∨ ok = false → f l n ok = false) ∧ (1 + l ≤ n ∧ ok = true → f l n ok = true)
def Post_weak (f : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool) : Prop := (n ≤ l ∨ ok = false → f l n ok = false) ∧ (ok = true ∧ l + 5 ≤ n → f l n ok = true)
def Post_unsound (f : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool) : Prop := (n ≤ l ∨ ok = false → f l n ok = false) ∧ (ok = true ∧ l ≤ n → f l n ok = true)

theorem exp81_gold_sound : ∀ (l n : Nat) (ok : Bool), Pre l n ok → Post_gold auditAppendAuthorized l n ok := by
  intro l n ok hpre
  simp only [auditAppendAuthorized, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases l)
    all_goals (try cases ok)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool), Pre l n ok → Post_gold g l n ok → g l n ok = auditAppendAuthorized l n ok := by
  intro g l n ok hpre hpost
  simp only [auditAppendAuthorized, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g l n ok <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool), Pre l n ok → (Post_gold g l n ok ↔ Post_rewrite g l n ok) := by
  intro g l n ok hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Bool → Bool) (l n : Nat) (ok : Bool), Pre l n ok → Post_gold g l n ok → Post_weak g l n ok := by
  intro g l n ok hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (l n : Nat) (ok : Bool), Pre l n ok → Post_weak f_bug l n ok := by
  intro l n ok hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases l)
    all_goals (try cases ok)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 5 6 true ∧ f_bug 5 6 true ≠ auditAppendAuthorized 5 6 true := by
  dsimp only [Pre, f_bug, auditAppendAuthorized]
  decide

theorem exp81_unsound_cex : Pre 5 5 true ∧ ¬ Post_unsound auditAppendAuthorized 5 5 true := by
  dsimp only [Pre, Post_unsound, auditAppendAuthorized]
  decide

theorem exp81_diff_0 : auditAppendAuthorized 0 0 false = false := by decide
theorem exp81_diff_1 : auditAppendAuthorized 1 1 true = false := by decide
theorem exp81_diff_2 : auditAppendAuthorized 2 2 false = false := by decide
theorem exp81_diff_3 : auditAppendAuthorized 3 3 true = false := by decide
theorem exp81_diff_4 : auditAppendAuthorized 5 5 false = false := by decide
theorem exp81_diff_5 : auditAppendAuthorized 9 9 true = false := by decide
theorem exp81_diff_6 : auditAppendAuthorized 10 10 false = false := by decide
theorem exp81_diff_7 : auditAppendAuthorized 13 13 true = false := by decide
theorem exp81_diff_8 : auditAppendAuthorized 32 32 true = false := by decide
theorem exp81_diff_9 : auditAppendAuthorized 34 34 false = false := by decide
theorem exp81_diff_10 : auditAppendAuthorized 64 64 true = false := by decide
theorem exp81_diff_11 : auditAppendAuthorized 65 65 true = false := by decide
theorem exp81_diff_12 : auditAppendAuthorized 92 92 true = false := by decide
theorem exp81_diff_13 : auditAppendAuthorized 45 65 true = true := by decide
theorem exp81_diff_14 : auditAppendAuthorized 15 80 false = false := by decide
theorem exp81_diff_15 : auditAppendAuthorized 11 67 false = false := by decide
theorem exp81_diff_16 : auditAppendAuthorized 45 56 true = true := by decide
theorem exp81_diff_17 : auditAppendAuthorized 95 30 true = false := by decide
theorem exp81_diff_18 : auditAppendAuthorized 34 32 true = false := by decide
theorem exp81_diff_19 : auditAppendAuthorized 12 65 false = false := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
