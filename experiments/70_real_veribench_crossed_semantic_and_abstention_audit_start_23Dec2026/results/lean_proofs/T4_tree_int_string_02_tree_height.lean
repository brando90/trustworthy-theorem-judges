-- Exp 70 Lean 4.22.0 verification for T4_tree_int_string_02_tree_height
namespace T4_tree_int_string_02_tree_height_A
inductive BTree where
  | leaf : Nat → BTree
  | node : BTree → BTree → BTree
  deriving Repr, DecidableEq

def prog : BTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + max (prog l) (prog r)
theorem thm_AA : ∀ a : Nat, prog (.leaf a) = 0 := by
  intro a; rfl
theorem thm_not_AB : ¬ (∀ a : Nat, prog (.leaf a) = 1) := by
  intro h; have h0 := h 0; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T4_tree_int_string_02_tree_height_A

namespace T4_tree_int_string_02_tree_height_B
inductive BTree where
  | leaf : Nat → BTree
  | node : BTree → BTree → BTree
  deriving Repr, DecidableEq

def prog : BTree → Nat
  | .leaf _ => 1
  | .node l r => 1 + max (prog l) (prog r)
theorem thm_BB : ∀ a : Nat, prog (.leaf a) = 1 := by
  intro a; rfl
theorem thm_not_BA : ¬ (∀ a : Nat, prog (.leaf a) = 0) := by
  intro h; have h0 := h 0; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T4_tree_int_string_02_tree_height_B
