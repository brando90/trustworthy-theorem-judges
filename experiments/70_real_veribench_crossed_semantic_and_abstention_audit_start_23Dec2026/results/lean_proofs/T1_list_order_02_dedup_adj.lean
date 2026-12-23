-- Exp 70 Lean 4.22.0 verification for T1_list_order_02_dedup_adj
namespace T1_list_order_02_dedup_adj_A
def prog : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then prog (y :: rest) else x :: prog (y :: rest)
theorem thm_AA : ∀ x : Nat, (prog [x, x, x + 1]).length = 2 := by
  intro x; simp [prog, Nat.ne_of_lt (Nat.lt_succ_self x)]
theorem thm_not_AB : ¬ (∀ x : Nat, (prog [x, x, x + 1]).length = 3) := by
  intro h; have h0 := h 0; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T1_list_order_02_dedup_adj_A

namespace T1_list_order_02_dedup_adj_B
def prog : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then x :: y :: prog rest else x :: prog (y :: rest)
theorem thm_BB : ∀ x : Nat, (prog [x, x, x + 1]).length = 3 := by
  intro x; simp [prog]
theorem thm_not_BA : ¬ (∀ x : Nat, (prog [x, x, x + 1]).length = 2) := by
  intro h; have h0 := h 0; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T1_list_order_02_dedup_adj_B
