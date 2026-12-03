import Mathlib

/-- Model of the Python `safe_heartbeat` function. -/
def safe_heartbeat (payload_len claimed_len : Int) : Int :=
  if claimed_len > payload_len then 0 else claimed_len

/-- Model of the Python `check` function. It returns true iff all fixed examples pass. -/
def check (candidate : Int → Int → Int) : Bool :=
  (candidate 3 3 == 3) &&
  (candidate 1 65535 == 0) &&
  (candidate 10 5 == 5) &&
  (candidate 0 1 == 0) &&
  (candidate 1000 1000 == 1000)

/-- Precondition: no restriction on inputs. -/
def Pre (payload_len claimed_len : Int) : Prop := True

/-- Postcondition: the result is zero exactly when the claimed length exceeds the payload length,
    otherwise it is the claimed length. -/
def Post (payload_len claimed_len : Int) (res : Int) : Prop :=
  res = if claimed_len > payload_len then 0 else claimed_len

/-- Main correctness theorem for `safe_heartbeat`. -/
theorem safe_heartbeat_correct (payload_len claimed_len : Int) :
    Pre payload_len claimed_len → Post payload_len claimed_len (safe_heartbeat payload_len claimed_len) := by
  intro _
  unfold safe_heartbeat Post
  rfl

/-- The fixed examples in `check` all pass for `safe_heartbeat`. -/
theorem check_correct : check safe_heartbeat = true := by
  unfold check safe_heartbeat
  decide

/-- When the claimed length does not exceed the payload, it is returned unchanged. -/
theorem safe_heartbeat_negatives_not_rejected (payload_len claimed_len : Int) :
    claimed_len ≤ payload_len → safe_heartbeat payload_len claimed_len = claimed_len := by
  intro h
  unfold safe_heartbeat
  have h' : ¬ (claimed_len > payload_len) := by linarith
  simp [h']

/-- When the claimed length exceeds the payload, zero is returned. -/
theorem safe_heartbeat_rejects_large (payload_len claimed_len : Int) :
    claimed_len > payload_len → safe_heartbeat payload_len claimed_len = 0 := by
  intro h
  unfold safe_heartbeat
  simp [h]

/-- The behavior of `safe_heartbeat` in terms of an if-expression. -/
theorem safe_heartbeat_behavior (payload_len claimed_len : Int) :
    safe_heartbeat payload_len claimed_len = if claimed_len > payload_len then 0 else claimed_len := by
  rfl
