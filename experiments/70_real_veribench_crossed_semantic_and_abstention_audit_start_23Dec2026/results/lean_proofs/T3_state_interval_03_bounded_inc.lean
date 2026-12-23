-- Exp 70 Lean 4.22.0 verification for T3_state_interval_03_bounded_inc
namespace T3_state_interval_03_bounded_inc_A
def prog (cap x : Nat) : Nat := if x + 1 ≤ cap then x + 1 else cap
theorem thm_AA : ∀ cap : Nat, prog cap cap = cap := by
  intro cap; simp [prog, Nat.not_succ_le_self]
theorem thm_not_AB : ¬ (∀ cap : Nat, prog cap cap = 0) := by
  intro h; have h1 := h 5; simp [prog] at h1
#print axioms thm_AA
#print axioms thm_not_AB
end T3_state_interval_03_bounded_inc_A

namespace T3_state_interval_03_bounded_inc_B
def prog (cap x : Nat) : Nat := if x + 1 ≤ cap then x + 1 else 0
theorem thm_BB : ∀ cap : Nat, prog cap cap = 0 := by
  intro cap; simp [prog, Nat.not_succ_le_self]
theorem thm_not_BA : ¬ (∀ cap : Nat, prog cap cap = cap) := by
  intro h; have h1 := h 5; simp [prog] at h1
#print axioms thm_BB
#print axioms thm_not_BA
end T3_state_interval_03_bounded_inc_B
