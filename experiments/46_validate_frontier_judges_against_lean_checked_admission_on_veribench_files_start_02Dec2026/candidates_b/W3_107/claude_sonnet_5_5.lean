import Mathlib

/-- Faithful implementation: returns true iff hop_count ≥ 3. -/
def safe_circuit_hops (hop_count : Int) : Bool :=
  decide (hop_count ≥ 3)

/-- Precondition: any integer is allowed. -/
def Pre (hop_count : Int) : Prop := True

/-- Postcondition: result is true exactly when hop_count is at least 3. -/
def Post (hop_count : Int) (r : Bool) : Prop :=
  (r = true ↔ hop_count ≥ 3)

/-- Main correctness theorem. -/
theorem safe_circuit_hops_correct (hop_count : Int) (h : Pre hop_count) :
    Post hop_count (safe_circuit_hops hop_count) := by
  unfold Post safe_circuit_hops
  simp

/-- Negative integers return false. -/
theorem safe_circuit_hops_neg (n : Int) (h : n < 0) :
    safe_circuit_hops n = false := by
  unfold safe_circuit_hops
  simp
  omega

/-- Monotonicity: more hops never turns a safe circuit unsafe. -/
theorem safe_circuit_hops_mono (a b : Int) (hab : a ≤ b)
    (h : safe_circuit_hops a = true) : safe_circuit_hops b = true := by
  unfold safe_circuit_hops at *
  simp at *
  omega

/-- The fixed examples from `check`. -/
theorem safe_circuit_hops_examples :
    safe_circuit_hops 3 = true ∧ safe_circuit_hops 5 = true ∧
    safe_circuit_hops 1 = false ∧ safe_circuit_hops 2 = false ∧
    safe_circuit_hops 0 = false := by
  unfold safe_circuit_hops
  decide
