import Mathlib

namespace SafePaddingOracle

/-- Python: `safe_padding_oracle(padding_valid, mac_valid)`.
Returns `0` when both supplied flags are true, and `1` otherwise. -/
def safe_padding_oracle (padding_valid mac_valid : Bool) : Int :=
  if padding_valid && mac_valid then 0 else 1

/-- Python: `check(candidate)`.
Runs the fixed examples from the test harness.  The Lean version returns `true`
when all fixed checks pass and `false` otherwise. -/
def check (candidate : Bool → Bool → Int) : Bool :=
  (candidate true true == 0) &&
  (candidate true false == 1) &&
  (candidate false false == 1) &&
  (candidate false true == 1) &&
  (candidate false false == 1)

/-- There is no additional precondition on the supplied flags. -/
def Pre (padding_valid mac_valid : Bool) : Prop :=
  True

/-- The intended result: `0` exactly when both flags are true, otherwise `1`. -/
def Post (padding_valid mac_valid : Bool) (result : Int) : Prop :=
  result = if padding_valid && mac_valid then 0 else 1

/-- Correctness of `safe_padding_oracle` with respect to `Pre` and `Post`. -/
theorem safe_padding_oracle_correct (padding_valid mac_valid : Bool) :
    Pre padding_valid mac_valid →
      Post padding_valid mac_valid (safe_padding_oracle padding_valid mac_valid) := by
  intro _
  unfold Post safe_padding_oracle
  rfl

/-- The fixed examples in `check` all pass for `safe_padding_oracle`. -/
theorem check_safe_padding_oracle_correct :
    check safe_padding_oracle = true := by
  rfl

end SafePaddingOracle
