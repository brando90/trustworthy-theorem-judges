-- Exp 70 Lean 4.22.0 verification for T3_state_interval_01_contains
namespace T3_state_interval_01_contains_A
structure Interval where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def prog (iv : Interval) (x : Nat) : Bool := decide (iv.lo ≤ x ∧ x ≤ iv.hi)
theorem thm_AA : ∀ lo hi : Nat, lo ≤ hi → prog { lo := lo, hi := hi } hi = true := by
  intro lo hi hle; simp [prog, hle]
theorem thm_not_AB : ¬ (∀ lo hi : Nat, lo ≤ hi → prog { lo := lo, hi := hi } hi = false) := by
  intro h; have h0 := h 0 5 (by decide); simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T3_state_interval_01_contains_A

namespace T3_state_interval_01_contains_B
structure Interval where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def prog (iv : Interval) (x : Nat) : Bool := decide (iv.lo ≤ x ∧ x < iv.hi)
theorem thm_BB : ∀ lo hi : Nat, lo ≤ hi → prog { lo := lo, hi := hi } hi = false := by
  intro lo hi hle; simp [prog]
theorem thm_not_BA : ¬ (∀ lo hi : Nat, lo ≤ hi → prog { lo := lo, hi := hi } hi = true) := by
  intro h; have h0 := h 0 5 (by decide); simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T3_state_interval_01_contains_B
