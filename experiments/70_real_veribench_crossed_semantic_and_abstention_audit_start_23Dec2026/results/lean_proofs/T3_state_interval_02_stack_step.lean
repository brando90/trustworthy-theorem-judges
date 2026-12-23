-- Exp 70 Lean 4.22.0 verification for T3_state_interval_02_stack_step
namespace T3_state_interval_02_stack_step_A
structure Stack where
  items : List Nat
  deriving Repr, DecidableEq

def prog (s : Stack) (x : Nat) : Stack := { items := x :: s.items }
theorem thm_AA : ∀ a b : Nat, (prog { items := [a] } b).items = [b, a] := by
  intro a b; rfl
theorem thm_not_AB : ¬ (∀ a b : Nat, (prog { items := [a] } b).items = [a, b]) := by
  intro h; have h0 := h 1 2; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T3_state_interval_02_stack_step_A

namespace T3_state_interval_02_stack_step_B
structure Stack where
  items : List Nat
  deriving Repr, DecidableEq

def prog (s : Stack) (x : Nat) : Stack := { items := s.items ++ [x] }
theorem thm_BB : ∀ a b : Nat, (prog { items := [a] } b).items = [a, b] := by
  intro a b; rfl
theorem thm_not_BA : ¬ (∀ a b : Nat, (prog { items := [a] } b).items = [b, a]) := by
  intro h; have h0 := h 1 2; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T3_state_interval_02_stack_step_B
