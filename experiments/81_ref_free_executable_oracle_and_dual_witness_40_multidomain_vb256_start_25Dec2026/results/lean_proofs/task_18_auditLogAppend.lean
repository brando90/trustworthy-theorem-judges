-- Experiment 81 Task 18: gov_cert_set_synthetic__my_audit_log_append (gov_cert)
def auditLogAppend (currentLen : Nat) : Nat := currentLen + 1

def f_bug (n : Nat) := if 5 ≤ n then n + 1 else 1

def Pre (n : Nat) : Prop := True
def Post_gold (f : Nat → Nat) (n : Nat) : Prop := (n = 0 → f n = 1) ∧ (1 ≤ n → f n = n + 1)
def Post_rewrite (f : Nat → Nat) (n : Nat) : Prop := (1 ≤ n → f n = 1 + n) ∧ (n = 0 → f n = 1)
def Post_weak (f : Nat → Nat) (n : Nat) : Prop := (5 ≤ n → f n = n + 1) ∧ (n = 0 → f n = 1)
def Post_unsound (f : Nat → Nat) (n : Nat) : Prop := (1 ≤ n → f n = n + 2) ∧ (n = 0 → f n = 1)

theorem exp81_gold_sound : ∀ (n : Nat), Pre n → Post_gold auditLogAppend n := by
  intro n hpre
  simp only [auditLogAppend, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases n)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat) (n : Nat), Pre n → Post_gold g n → g n = auditLogAppend n := by
  intro g n hpre hpost
  simp only [auditLogAppend, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g n <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat) (n : Nat), Pre n → (Post_gold g n ↔ Post_rewrite g n) := by
  intro g n hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat) (n : Nat), Pre n → Post_gold g n → Post_weak g n := by
  intro g n hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (n : Nat), Pre n → Post_weak f_bug n := by
  intro n hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases n)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 2 ∧ f_bug 2 ≠ auditLogAppend 2 := by
  dsimp only [Pre, f_bug, auditLogAppend]
  decide

theorem exp81_unsound_cex : Pre 1 ∧ ¬ Post_unsound auditLogAppend 1 := by
  dsimp only [Pre, Post_unsound, auditLogAppend]
  decide

theorem exp81_diff_0 : auditLogAppend 0 = 1 := by decide
theorem exp81_diff_1 : auditLogAppend 1 = 2 := by decide
theorem exp81_diff_2 : auditLogAppend 2 = 3 := by decide
theorem exp81_diff_3 : auditLogAppend 3 = 4 := by decide
theorem exp81_diff_4 : auditLogAppend 5 = 6 := by decide
theorem exp81_diff_5 : auditLogAppend 9 = 10 := by decide
theorem exp81_diff_6 : auditLogAppend 10 = 11 := by decide
theorem exp81_diff_7 : auditLogAppend 13 = 14 := by decide
theorem exp81_diff_8 : auditLogAppend 32 = 33 := by decide
theorem exp81_diff_9 : auditLogAppend 34 = 35 := by decide
theorem exp81_diff_10 : auditLogAppend 64 = 65 := by decide
theorem exp81_diff_11 : auditLogAppend 65 = 66 := by decide
theorem exp81_diff_12 : auditLogAppend 92 = 93 := by decide
theorem exp81_diff_13 : auditLogAppend 61 = 62 := by decide
theorem exp81_diff_14 : auditLogAppend 27 = 28 := by decide
theorem exp81_diff_15 : auditLogAppend 94 = 95 := by decide
theorem exp81_diff_16 : auditLogAppend 85 = 86 := by decide
theorem exp81_diff_17 : auditLogAppend 33 = 34 := by decide
theorem exp81_diff_18 : auditLogAppend 61 = 62 := by decide
theorem exp81_diff_19 : auditLogAppend 59 = 60 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
