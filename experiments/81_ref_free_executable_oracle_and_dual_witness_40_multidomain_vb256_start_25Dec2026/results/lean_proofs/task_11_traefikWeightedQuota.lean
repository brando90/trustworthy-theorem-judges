-- Experiment 81 Task 11: critical_infra_set_real__my_traefik_weighted_quota (critical_infra)
def traefikWeightedQuota (used quota request : Nat) : Nat := if quota + 1 ≤ used + request then used else used + request

def f_bug (u q req : Nat) := if u + req + 3 ≤ q then u + req else u

def Pre (u q req : Nat) : Prop := u ≤ q ∧ 1 ≤ q
def Post_gold (f : Nat → Nat → Nat → Nat) (u q req : Nat) : Prop := (u + req ≤ q → f u q req = u + req) ∧ (q + 1 ≤ u + req → f u q req = u)
def Post_rewrite (f : Nat → Nat → Nat → Nat) (u q req : Nat) : Prop := (1 + q ≤ req + u → f u q req = u) ∧ (req + u ≤ q → f u q req = req + u)
def Post_weak (f : Nat → Nat → Nat → Nat) (u q req : Nat) : Prop := (q + 1 ≤ u + req → f u q req = u) ∧ (u + req + 3 ≤ q → f u q req = u + req)
def Post_unsound (f : Nat → Nat → Nat → Nat) (u q req : Nat) : Prop := (q + 1 ≤ u + req → f u q req = u) ∧ (u + req ≤ q → f u q req = q)

theorem exp81_gold_sound : ∀ (u q req : Nat), Pre u q req → Post_gold traefikWeightedQuota u q req := by
  intro u q req hpre
  simp only [traefikWeightedQuota, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases u)
    all_goals (try cases req)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat) (u q req : Nat), Pre u q req → Post_gold g u q req → g u q req = traefikWeightedQuota u q req := by
  intro g u q req hpre hpost
  simp only [traefikWeightedQuota, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g u q req <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat) (u q req : Nat), Pre u q req → (Post_gold g u q req ↔ Post_rewrite g u q req) := by
  intro g u q req hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat) (u q req : Nat), Pre u q req → Post_gold g u q req → Post_weak g u q req := by
  intro g u q req hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (u q req : Nat), Pre u q req → Post_weak f_bug u q req := by
  intro u q req hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases u)
    all_goals (try cases req)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 1 3 1 ∧ f_bug 1 3 1 ≠ traefikWeightedQuota 1 3 1 := by
  dsimp only [Pre, f_bug, traefikWeightedQuota]
  decide

theorem exp81_unsound_cex : Pre 1 5 1 ∧ ¬ Post_unsound traefikWeightedQuota 1 5 1 := by
  dsimp only [Pre, Post_unsound, traefikWeightedQuota]
  decide

theorem exp81_diff_0 : traefikWeightedQuota 0 1 0 = 0 := by decide
theorem exp81_diff_1 : traefikWeightedQuota 3 3 1 = 3 := by decide
theorem exp81_diff_2 : traefikWeightedQuota 1 5 5 = 1 := by decide
theorem exp81_diff_3 : traefikWeightedQuota 0 10 10 = 10 := by decide
theorem exp81_diff_4 : traefikWeightedQuota 50 50 0 = 50 := by decide
theorem exp81_diff_5 : traefikWeightedQuota 1 1 1 = 1 := by decide
theorem exp81_diff_6 : traefikWeightedQuota 0 3 5 = 0 := by decide
theorem exp81_diff_7 : traefikWeightedQuota 5 5 10 = 5 := by decide
theorem exp81_diff_8 : traefikWeightedQuota 1 10 0 = 1 := by decide
theorem exp81_diff_9 : traefikWeightedQuota 0 50 1 = 1 := by decide
theorem exp81_diff_10 : traefikWeightedQuota 11 19 7 = 18 := by decide
theorem exp81_diff_11 : traefikWeightedQuota 2 25 8 = 10 := by decide
theorem exp81_diff_12 : traefikWeightedQuota 2 9 4 = 6 := by decide
theorem exp81_diff_13 : traefikWeightedQuota 32 33 22 = 32 := by decide
theorem exp81_diff_14 : traefikWeightedQuota 4 9 12 = 4 := by decide
theorem exp81_diff_15 : traefikWeightedQuota 1 4 4 = 1 := by decide
theorem exp81_diff_16 : traefikWeightedQuota 30 43 10 = 40 := by decide
theorem exp81_diff_17 : traefikWeightedQuota 49 49 14 = 49 := by decide
theorem exp81_diff_18 : traefikWeightedQuota 2 14 27 = 2 := by decide
theorem exp81_diff_19 : traefikWeightedQuota 3 6 26 = 3 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
