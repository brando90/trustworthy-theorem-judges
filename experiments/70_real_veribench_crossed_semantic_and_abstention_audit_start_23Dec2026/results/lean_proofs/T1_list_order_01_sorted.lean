-- Exp 70 Lean 4.22.0 verification for T1_list_order_01_sorted
namespace T1_list_order_01_sorted_A
def prog : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x ≤ y) && prog (y :: rest)
theorem thm_AA : ∀ xs : List Nat, prog [1, 1, 2] = true ∧ prog (xs ++ []) = prog xs := by
  intro xs; simp [prog]
theorem thm_not_AB : ¬ (∀ xs : List Nat, prog [1, 1, 2] = false ∧ prog (xs ++ []) = prog xs) := by
  intro h; have h1 := (h []).1; simp [prog] at h1
#print axioms thm_AA
#print axioms thm_not_AB
end T1_list_order_01_sorted_A

namespace T1_list_order_01_sorted_B
def prog : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && prog (y :: rest)
theorem thm_BB : ∀ xs : List Nat, prog [1, 1, 2] = false ∧ prog (xs ++ []) = prog xs := by
  intro xs; simp [prog]
theorem thm_not_BA : ¬ (∀ xs : List Nat, prog [1, 1, 2] = true ∧ prog (xs ++ []) = prog xs) := by
  intro h; have h1 := (h []).1; simp [prog] at h1
#print axioms thm_BB
#print axioms thm_not_BA
end T1_list_order_01_sorted_B
