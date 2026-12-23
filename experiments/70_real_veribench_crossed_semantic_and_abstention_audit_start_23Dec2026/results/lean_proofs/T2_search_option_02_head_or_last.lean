-- Exp 70 Lean 4.22.0 verification for T2_search_option_02_head_or_last
namespace T2_search_option_02_head_or_last_A
def prog (xs : List Nat) : Option Nat := xs.head?
theorem thm_AA : ∀ a b : Nat, prog [a, b] = some a := by
  intro a b; rfl
theorem thm_not_AB : ¬ (∀ a b : Nat, prog [a, b] = some b) := by
  intro h; have h0 := h 0 1; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T2_search_option_02_head_or_last_A

namespace T2_search_option_02_head_or_last_B
def prog (xs : List Nat) : Option Nat := xs.getLast?
theorem thm_BB : ∀ a b : Nat, prog [a, b] = some b := by
  intro a b; rfl
theorem thm_not_BA : ¬ (∀ a b : Nat, prog [a, b] = some a) := by
  intro h; have h0 := h 0 1; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T2_search_option_02_head_or_last_B
