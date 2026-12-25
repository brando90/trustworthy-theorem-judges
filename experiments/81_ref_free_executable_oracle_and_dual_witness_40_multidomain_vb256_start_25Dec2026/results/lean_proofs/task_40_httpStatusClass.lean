-- Experiment 81 Task 40: rfc_set_synthetic__my_http_status_class (rfc)
def httpStatusClass (code : Nat) : Nat := code / 100

def f_bug (c : Nat) := if c ≤ 299 || 400 ≤ c then c / 100 else 0

def Pre (c : Nat) : Prop := 100 ≤ c ∧ c ≤ 599
def Post_gold (f : Nat → Nat) (c : Nat) : Prop := (c ≤ 299 → f c = c / 100) ∧ (300 ≤ c → f c = c / 100)
def Post_rewrite (f : Nat → Nat) (c : Nat) : Prop := (300 ≤ c → f c = c / 100) ∧ (c ≤ 299 → f c = c / 100)
def Post_weak (f : Nat → Nat) (c : Nat) : Prop := (400 ≤ c → f c = c / 100) ∧ (c ≤ 299 → f c = c / 100)
def Post_unsound (f : Nat → Nat) (c : Nat) : Prop := (300 ≤ c → f c = c / 100 + 1) ∧ (c ≤ 299 → f c = c / 100)

theorem exp81_gold_sound : ∀ (c : Nat), Pre c → Post_gold httpStatusClass c := by
  intro c hpre
  simp only [httpStatusClass, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases c)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat) (c : Nat), Pre c → Post_gold g c → g c = httpStatusClass c := by
  intro g c hpre hpost
  simp only [httpStatusClass, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g c <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat) (c : Nat), Pre c → (Post_gold g c ↔ Post_rewrite g c) := by
  intro g c hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat) (c : Nat), Pre c → Post_gold g c → Post_weak g c := by
  intro g c hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (c : Nat), Pre c → Post_weak f_bug c := by
  intro c hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases c)
    all_goals (try cases c)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 350 ∧ f_bug 350 ≠ httpStatusClass 350 := by
  dsimp only [Pre, f_bug, httpStatusClass]
  decide

theorem exp81_unsound_cex : Pre 300 ∧ ¬ Post_unsound httpStatusClass 300 := by
  dsimp only [Pre, Post_unsound, httpStatusClass]
  decide

theorem exp81_diff_0 : httpStatusClass 100 = 1 := by decide
theorem exp81_diff_1 : httpStatusClass 200 = 2 := by decide
theorem exp81_diff_2 : httpStatusClass 299 = 2 := by decide
theorem exp81_diff_3 : httpStatusClass 300 = 3 := by decide
theorem exp81_diff_4 : httpStatusClass 350 = 3 := by decide
theorem exp81_diff_5 : httpStatusClass 400 = 4 := by decide
theorem exp81_diff_6 : httpStatusClass 599 = 5 := by decide
theorem exp81_diff_7 : httpStatusClass 100 = 1 := by decide
theorem exp81_diff_8 : httpStatusClass 200 = 2 := by decide
theorem exp81_diff_9 : httpStatusClass 299 = 2 := by decide
theorem exp81_diff_10 : httpStatusClass 534 = 5 := by decide
theorem exp81_diff_11 : httpStatusClass 238 = 2 := by decide
theorem exp81_diff_12 : httpStatusClass 509 = 5 := by decide
theorem exp81_diff_13 : httpStatusClass 308 = 3 := by decide
theorem exp81_diff_14 : httpStatusClass 369 = 3 := by decide
theorem exp81_diff_15 : httpStatusClass 242 = 2 := by decide
theorem exp81_diff_16 : httpStatusClass 209 = 2 := by decide
theorem exp81_diff_17 : httpStatusClass 175 = 1 := by decide
theorem exp81_diff_18 : httpStatusClass 511 = 5 := by decide
theorem exp81_diff_19 : httpStatusClass 463 = 4 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
