-- Exp 70 Lean 4.22.0 verification for T2_search_option_04_safe_div
namespace T2_search_option_04_safe_div_A
def prog (a b : Nat) : Option Nat := if b == 0 then none else some (a / b)
theorem thm_AA : ∀ a : Nat, prog a 0 = none ∧ prog a 1 = some a := by
  intro a; simp [prog]
theorem thm_not_AB : ¬ (∀ a : Nat, prog a 0 = some 0 ∧ prog a 1 = some a) := by
  intro h; have h0 := (h 3).1; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T2_search_option_04_safe_div_A

namespace T2_search_option_04_safe_div_B
def prog (a b : Nat) : Option Nat := if b == 0 then some 0 else some (a / b)
theorem thm_BB : ∀ a : Nat, prog a 0 = some 0 ∧ prog a 1 = some a := by
  intro a; simp [prog]
theorem thm_not_BA : ¬ (∀ a : Nat, prog a 0 = none ∧ prog a 1 = some a) := by
  intro h; have h0 := (h 3).1; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T2_search_option_04_safe_div_B
