-- Experiment 81 Task 10: critical_infra_set_synthetic__my_consensus_quorum_read (critical_infra)
def consensusQuorumRead (reads writes nodes : Nat) : Nat := if nodes + 1 ≤ reads + writes then 1 else 0

def f_bug (r w n : Nat) := if n + 5 ≤ r + w then 1 else 0

def Pre (r w n : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat → Nat) (r w n : Nat) : Prop := (n + 1 ≤ r + w → f r w n = 1) ∧ (r + w ≤ n → f r w n = 0)
def Post_rewrite (f : Nat → Nat → Nat → Nat) (r w n : Nat) : Prop := (w + r ≤ n → f r w n = 0) ∧ (1 + n ≤ w + r → f r w n = 1)
def Post_weak (f : Nat → Nat → Nat → Nat) (r w n : Nat) : Prop := (r + w ≤ n → f r w n = 0) ∧ (n + 5 ≤ r + w → f r w n = 1)
def Post_unsound (f : Nat → Nat → Nat → Nat) (r w n : Nat) : Prop := (r + w ≤ n → f r w n = 0) ∧ (n ≤ r + w → f r w n = 1)

theorem exp81_gold_sound : ∀ (r w n : Nat), Pre r w n → Post_gold consensusQuorumRead r w n := by
  intro r w n hpre
  simp only [consensusQuorumRead, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases r)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat) (r w n : Nat), Pre r w n → Post_gold g r w n → g r w n = consensusQuorumRead r w n := by
  intro g r w n hpre hpost
  simp only [consensusQuorumRead, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g r w n <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat) (r w n : Nat), Pre r w n → (Post_gold g r w n ↔ Post_rewrite g r w n) := by
  intro g r w n hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat) (r w n : Nat), Pre r w n → Post_gold g r w n → Post_weak g r w n := by
  intro g r w n hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (r w n : Nat), Pre r w n → Post_weak f_bug r w n := by
  intro r w n hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases r)
    all_goals (try cases n)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 2 2 3 ∧ f_bug 2 2 3 ≠ consensusQuorumRead 2 2 3 := by
  dsimp only [Pre, f_bug, consensusQuorumRead]
  decide

theorem exp81_unsound_cex : Pre 2 1 3 ∧ ¬ Post_unsound consensusQuorumRead 2 1 3 := by
  dsimp only [Pre, Post_unsound, consensusQuorumRead]
  decide

theorem exp81_diff_0 : consensusQuorumRead 0 0 0 = 0 := by decide
theorem exp81_diff_1 : consensusQuorumRead 1 1 1 = 1 := by decide
theorem exp81_diff_2 : consensusQuorumRead 2 2 2 = 1 := by decide
theorem exp81_diff_3 : consensusQuorumRead 3 3 3 = 1 := by decide
theorem exp81_diff_4 : consensusQuorumRead 5 5 5 = 1 := by decide
theorem exp81_diff_5 : consensusQuorumRead 9 9 9 = 1 := by decide
theorem exp81_diff_6 : consensusQuorumRead 10 10 10 = 1 := by decide
theorem exp81_diff_7 : consensusQuorumRead 13 13 13 = 1 := by decide
theorem exp81_diff_8 : consensusQuorumRead 32 32 32 = 1 := by decide
theorem exp81_diff_9 : consensusQuorumRead 34 34 34 = 1 := by decide
theorem exp81_diff_10 : consensusQuorumRead 64 64 64 = 1 := by decide
theorem exp81_diff_11 : consensusQuorumRead 65 65 65 = 1 := by decide
theorem exp81_diff_12 : consensusQuorumRead 92 92 92 = 1 := by decide
theorem exp81_diff_13 : consensusQuorumRead 58 21 31 = 1 := by decide
theorem exp81_diff_14 : consensusQuorumRead 42 57 92 = 1 := by decide
theorem exp81_diff_15 : consensusQuorumRead 79 39 39 = 1 := by decide
theorem exp81_diff_16 : consensusQuorumRead 74 83 30 = 1 := by decide
theorem exp81_diff_17 : consensusQuorumRead 85 45 34 = 1 := by decide
theorem exp81_diff_18 : consensusQuorumRead 25 24 69 = 0 := by decide
theorem exp81_diff_19 : consensusQuorumRead 66 77 34 = 1 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
