-- Experiment 81 Task 14: crypto_set_real__my_base64url_padding_len (crypto)
def base64urlPaddingLen (byteLen : Nat) : Nat := if byteLen % 3 == 0 then 0 else if byteLen % 3 == 1 then 2 else 1

def f_bug (n : Nat) := if n % 3 == 0 then 0 else 1

def Pre (n : Nat) : Prop := True
def Post_gold (f : Nat → Nat) (n : Nat) : Prop := (n % 3 = 0 → f n = 0) ∧ (n % 3 = 1 → f n = 2) ∧ (n % 3 = 2 → f n = 1)
def Post_rewrite (f : Nat → Nat) (n : Nat) : Prop := (n % 3 = 2 → f n = 1) ∧ (n % 3 = 1 → f n = 2) ∧ (n % 3 = 0 → f n = 0)
def Post_weak (f : Nat → Nat) (n : Nat) : Prop := (n % 3 = 2 → f n = 1) ∧ (n % 3 = 0 → f n = 0)
def Post_unsound (f : Nat → Nat) (n : Nat) : Prop := (n % 3 = 2 → f n = 1) ∧ (n % 3 = 1 → f n = 1) ∧ (n % 3 = 0 → f n = 0)

theorem exp81_gold_sound : ∀ (n : Nat), Pre n → Post_gold base64urlPaddingLen n := by
  intro n hpre
  simp only [base64urlPaddingLen, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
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

theorem exp81_gold_unique : ∀ (g : Nat → Nat) (n : Nat), Pre n → Post_gold g n → g n = base64urlPaddingLen n := by
  intro g n hpre hpost
  simp only [base64urlPaddingLen, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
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

theorem exp81_weak_bug_diff : Pre 1 ∧ f_bug 1 ≠ base64urlPaddingLen 1 := by
  dsimp only [Pre, f_bug, base64urlPaddingLen]
  decide

theorem exp81_unsound_cex : Pre 1 ∧ ¬ Post_unsound base64urlPaddingLen 1 := by
  dsimp only [Pre, Post_unsound, base64urlPaddingLen]
  decide

theorem exp81_diff_0 : base64urlPaddingLen 0 = 0 := by decide
theorem exp81_diff_1 : base64urlPaddingLen 1 = 2 := by decide
theorem exp81_diff_2 : base64urlPaddingLen 2 = 1 := by decide
theorem exp81_diff_3 : base64urlPaddingLen 3 = 0 := by decide
theorem exp81_diff_4 : base64urlPaddingLen 5 = 1 := by decide
theorem exp81_diff_5 : base64urlPaddingLen 9 = 0 := by decide
theorem exp81_diff_6 : base64urlPaddingLen 10 = 2 := by decide
theorem exp81_diff_7 : base64urlPaddingLen 13 = 2 := by decide
theorem exp81_diff_8 : base64urlPaddingLen 32 = 1 := by decide
theorem exp81_diff_9 : base64urlPaddingLen 34 = 2 := by decide
theorem exp81_diff_10 : base64urlPaddingLen 64 = 2 := by decide
theorem exp81_diff_11 : base64urlPaddingLen 65 = 1 := by decide
theorem exp81_diff_12 : base64urlPaddingLen 92 = 1 := by decide
theorem exp81_diff_13 : base64urlPaddingLen 62 = 1 := by decide
theorem exp81_diff_14 : base64urlPaddingLen 8 = 1 := by decide
theorem exp81_diff_15 : base64urlPaddingLen 46 = 2 := by decide
theorem exp81_diff_16 : base64urlPaddingLen 89 = 1 := by decide
theorem exp81_diff_17 : base64urlPaddingLen 66 = 0 := by decide
theorem exp81_diff_18 : base64urlPaddingLen 36 = 0 := by decide
theorem exp81_diff_19 : base64urlPaddingLen 38 = 1 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
