import Mathlib

/-- Return `true` when the supplied session IDs are equal and the fingerprint flag is `true`.
Otherwise return `false`. -/
def safe_sensor_replay
    (sensor_session_id enclave_session_id : Int)
    (fingerprint_match : Bool) : Bool :=
  if sensor_session_id = enclave_session_id then fingerprint_match else false

/-- Precondition for `safe_sensor_replay`: no additional assumptions are required. -/
def Pre
    (sensor_session_id enclave_session_id : Int)
    (fingerprint_match : Bool) : Prop :=
  True

/-- Postcondition: the result is `true` exactly when the session IDs match and the flag is `true`. -/
def Post
    (sensor_session_id enclave_session_id : Int)
    (fingerprint_match result : Bool) : Prop :=
  result = true ↔
    (sensor_session_id = enclave_session_id ∧ fingerprint_match = true)

/-- Main correctness theorem for `safe_sensor_replay`. -/
theorem safe_sensor_replay_correct
    (sensor_session_id enclave_session_id : Int)
    (fingerprint_match : Bool) :
    Pre sensor_session_id enclave_session_id fingerprint_match →
      Post sensor_session_id enclave_session_id fingerprint_match
        (safe_sensor_replay sensor_session_id enclave_session_id fingerprint_match) := by
  intro _
  unfold Post safe_sensor_replay
  by_cases h : sensor_session_id = enclave_session_id
  · simp [h]
  · simp [h]

/-- Run the fixed examples from the Python `check` function.
Returns `true` exactly when all supplied candidate results match the expected values. -/
def check (candidate : Int → Int → Bool → Bool) : Bool :=
  decide (candidate 42 42 true = true) &&
  decide (candidate 1 42 true = false) &&
  decide (candidate 42 42 false = false) &&
  decide (candidate 0 9999 true = false) &&
  decide (candidate 0 42 false = false) &&
  true

/-- The fixed examples all pass for `safe_sensor_replay`. -/
theorem check_correct : check safe_sensor_replay = true := by
  decide
