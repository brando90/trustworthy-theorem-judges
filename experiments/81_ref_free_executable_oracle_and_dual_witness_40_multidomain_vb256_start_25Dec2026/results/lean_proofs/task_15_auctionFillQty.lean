-- Experiment 81 Task 15: finance_set_synthetic__my_auction_fill_qty (finance)
def auctionFillQty (buyQty sellQty : Nat) : Nat := if buyQty ≤ sellQty then buyQty else sellQty

def f_bug (b s : Nat) := if s + 5 ≤ b then s else b

def Pre (b s : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat) (b s : Nat) : Prop := (b ≤ s → f b s = b) ∧ (s + 1 ≤ b → f b s = s)
def Post_rewrite (f : Nat → Nat → Nat) (b s : Nat) : Prop := (1 + s ≤ b → f b s = s) ∧ (b ≤ s → f b s = b)
def Post_weak (f : Nat → Nat → Nat) (b s : Nat) : Prop := (s + 5 ≤ b → f b s = s) ∧ (b ≤ s → f b s = b)
def Post_unsound (f : Nat → Nat → Nat) (b s : Nat) : Prop := (s + 1 ≤ b → f b s = s) ∧ (b ≤ s + 2 → f b s = b)

theorem exp81_gold_sound : ∀ (b s : Nat), Pre b s → Post_gold auctionFillQty b s := by
  intro b s hpre
  simp only [auctionFillQty, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases b)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat) (b s : Nat), Pre b s → Post_gold g b s → g b s = auctionFillQty b s := by
  intro g b s hpre hpost
  simp only [auctionFillQty, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g b s <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat) (b s : Nat), Pre b s → (Post_gold g b s ↔ Post_rewrite g b s) := by
  intro g b s hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat) (b s : Nat), Pre b s → Post_gold g b s → Post_weak g b s := by
  intro g b s hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (b s : Nat), Pre b s → Post_weak f_bug b s := by
  intro b s hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases b)
    all_goals (try cases s)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 3 1 ∧ f_bug 3 1 ≠ auctionFillQty 3 1 := by
  dsimp only [Pre, f_bug, auctionFillQty]
  decide

theorem exp81_unsound_cex : Pre 2 1 ∧ ¬ Post_unsound auctionFillQty 2 1 := by
  dsimp only [Pre, Post_unsound, auctionFillQty]
  decide

theorem exp81_diff_0 : auctionFillQty 0 0 = 0 := by decide
theorem exp81_diff_1 : auctionFillQty 1 1 = 1 := by decide
theorem exp81_diff_2 : auctionFillQty 2 2 = 2 := by decide
theorem exp81_diff_3 : auctionFillQty 3 3 = 3 := by decide
theorem exp81_diff_4 : auctionFillQty 5 5 = 5 := by decide
theorem exp81_diff_5 : auctionFillQty 9 9 = 9 := by decide
theorem exp81_diff_6 : auctionFillQty 10 10 = 10 := by decide
theorem exp81_diff_7 : auctionFillQty 13 13 = 13 := by decide
theorem exp81_diff_8 : auctionFillQty 32 32 = 32 := by decide
theorem exp81_diff_9 : auctionFillQty 34 34 = 34 := by decide
theorem exp81_diff_10 : auctionFillQty 64 64 = 64 := by decide
theorem exp81_diff_11 : auctionFillQty 65 65 = 65 := by decide
theorem exp81_diff_12 : auctionFillQty 92 92 = 92 := by decide
theorem exp81_diff_13 : auctionFillQty 56 53 = 53 := by decide
theorem exp81_diff_14 : auctionFillQty 78 63 = 63 := by decide
theorem exp81_diff_15 : auctionFillQty 72 17 = 17 := by decide
theorem exp81_diff_16 : auctionFillQty 86 49 = 49 := by decide
theorem exp81_diff_17 : auctionFillQty 86 62 = 62 := by decide
theorem exp81_diff_18 : auctionFillQty 45 2 = 2 := by decide
theorem exp81_diff_19 : auctionFillQty 45 19 = 19 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
