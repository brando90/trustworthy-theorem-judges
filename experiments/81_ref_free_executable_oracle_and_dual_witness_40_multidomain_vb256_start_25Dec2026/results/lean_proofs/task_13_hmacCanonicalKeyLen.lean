-- Experiment 81 Task 13: crypto_set_real__my_hmac_canonical_key_len (crypto)
def hmacCanonicalKeyLen (keyLen : Nat) : Nat := if 65 ≤ keyLen then 32 else keyLen

def f_bug (k : Nat) := if 70 ≤ k then 32 else k

def Pre (k : Nat) : Prop := True
def Post_gold (f : Nat → Nat) (k : Nat) : Prop := (k ≤ 64 → f k = k) ∧ (65 ≤ k → f k = 32)
def Post_rewrite (f : Nat → Nat) (k : Nat) : Prop := (65 ≤ k → f k = 32) ∧ (k ≤ 64 → f k = k)
def Post_weak (f : Nat → Nat) (k : Nat) : Prop := (70 ≤ k → f k = 32) ∧ (k ≤ 64 → f k = k)
def Post_unsound (f : Nat → Nat) (k : Nat) : Prop := (64 ≤ k → f k = 32) ∧ (k ≤ 64 → f k = k)

theorem exp81_gold_sound : ∀ (k : Nat), Pre k → Post_gold hmacCanonicalKeyLen k := by
  intro k hpre
  simp only [hmacCanonicalKeyLen, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases k)
    all_goals (try cases k)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat) (k : Nat), Pre k → Post_gold g k → g k = hmacCanonicalKeyLen k := by
  intro g k hpre hpost
  simp only [hmacCanonicalKeyLen, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g k <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat) (k : Nat), Pre k → (Post_gold g k ↔ Post_rewrite g k) := by
  intro g k hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat) (k : Nat), Pre k → Post_gold g k → Post_weak g k := by
  intro g k hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (k : Nat), Pre k → Post_weak f_bug k := by
  intro k hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases k)
    all_goals (try cases k)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 65 ∧ f_bug 65 ≠ hmacCanonicalKeyLen 65 := by
  dsimp only [Pre, f_bug, hmacCanonicalKeyLen]
  decide

theorem exp81_unsound_cex : Pre 64 ∧ ¬ Post_unsound hmacCanonicalKeyLen 64 := by
  dsimp only [Pre, Post_unsound, hmacCanonicalKeyLen]
  decide

theorem exp81_diff_0 : hmacCanonicalKeyLen 0 = 0 := by decide
theorem exp81_diff_1 : hmacCanonicalKeyLen 1 = 1 := by decide
theorem exp81_diff_2 : hmacCanonicalKeyLen 2 = 2 := by decide
theorem exp81_diff_3 : hmacCanonicalKeyLen 3 = 3 := by decide
theorem exp81_diff_4 : hmacCanonicalKeyLen 5 = 5 := by decide
theorem exp81_diff_5 : hmacCanonicalKeyLen 9 = 9 := by decide
theorem exp81_diff_6 : hmacCanonicalKeyLen 10 = 10 := by decide
theorem exp81_diff_7 : hmacCanonicalKeyLen 13 = 13 := by decide
theorem exp81_diff_8 : hmacCanonicalKeyLen 32 = 32 := by decide
theorem exp81_diff_9 : hmacCanonicalKeyLen 34 = 34 := by decide
theorem exp81_diff_10 : hmacCanonicalKeyLen 64 = 64 := by decide
theorem exp81_diff_11 : hmacCanonicalKeyLen 65 = 32 := by decide
theorem exp81_diff_12 : hmacCanonicalKeyLen 92 = 32 := by decide
theorem exp81_diff_13 : hmacCanonicalKeyLen 75 = 32 := by decide
theorem exp81_diff_14 : hmacCanonicalKeyLen 93 = 32 := by decide
theorem exp81_diff_15 : hmacCanonicalKeyLen 73 = 32 := by decide
theorem exp81_diff_16 : hmacCanonicalKeyLen 85 = 32 := by decide
theorem exp81_diff_17 : hmacCanonicalKeyLen 73 = 32 := by decide
theorem exp81_diff_18 : hmacCanonicalKeyLen 46 = 46 := by decide
theorem exp81_diff_19 : hmacCanonicalKeyLen 46 = 46 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
