import Mathlib

/-- Return `true` exactly when `hop_count` is at least 3. -/
def safe_circuit_hops (hop_count : Int) : Bool :=
  decide (hop_count ≥ 3)

/-- The fixed examples from the Python `check` function, expressed as a proposition. -/
def check : Prop :=
  safe_circuit_hops 3 = true ∧
  safe_circuit_hops 5 = true ∧
  safe_circuit_hops 1 = false ∧
  safe_circuit_hops 2 = false ∧
  safe_circuit_hops 0 = false

/-- There is no restriction on the input `hop_count`. -/
def Pre (hop_count : Int) : Prop :=
  True

/-- The result is `true` iff the hop count is at least 3; equivalently, it is `false`
iff the hop count is less than 3. -/
def Post (hop_count : Int) (result : Bool) : Prop :=
  (result = true ↔ hop_count ≥ 3) ∧
  (result = false ↔ hop_count < 3)

/-- Correctness specification for `safe_circuit_hops`. -/
theorem safe_circuit_hops_correct (hop_count : Int) (_h : Pre hop_count) :
    Post hop_count (safe_circuit_hops hop_count) := by
  unfold Post
  constructor
  · unfold safe_circuit_hops
    exact decide_eq_true_iff
  · unfold safe_circuit_hops
    rw [decide_eq_false_iff_not]
    exact not_le

/-- The examples in the Python `check` function all pass. -/
theorem check_holds : check := by
  unfold check safe_circuit_hops
  decide
