-- Exp 70 Lean 4.22.0 verification for T4_tree_int_string_01_tree_count
namespace T4_tree_int_string_01_tree_count_A
inductive BTree where
  | leaf : Nat → BTree
  | node : BTree → BTree → BTree
  deriving Repr, DecidableEq

def prog : BTree → Nat
  | .leaf _ => 1
  | .node l r => 1 + prog l + prog r
theorem thm_AA : ∀ a b : Nat, prog (.node (.leaf a) (.leaf b)) = 3 := by
  intro a b; rfl
theorem thm_not_AB : ¬ (∀ a b : Nat, prog (.node (.leaf a) (.leaf b)) = 2) := by
  intro h; have h0 := h 1 2; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T4_tree_int_string_01_tree_count_A

namespace T4_tree_int_string_01_tree_count_B
inductive BTree where
  | leaf : Nat → BTree
  | node : BTree → BTree → BTree
  deriving Repr, DecidableEq

def prog : BTree → Nat
  | .leaf _ => 1
  | .node l r => prog l + prog r
theorem thm_BB : ∀ a b : Nat, prog (.node (.leaf a) (.leaf b)) = 2 := by
  intro a b; rfl
theorem thm_not_BA : ¬ (∀ a b : Nat, prog (.node (.leaf a) (.leaf b)) = 3) := by
  intro h; have h0 := h 1 2; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T4_tree_int_string_01_tree_count_B
