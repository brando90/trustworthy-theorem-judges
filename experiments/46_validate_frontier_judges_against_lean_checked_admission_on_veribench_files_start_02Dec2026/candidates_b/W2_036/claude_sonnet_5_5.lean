import Mathlib

/-- Faithful implementation of `safe_heartbeat`. -/
def safeHeartbeat (payloadLen claimedLen : Int) : Int :=
  if claimedLen > payloadLen then 0 else claimedLen

/-- Precondition: none (any integers are accepted, negatives are not rejected). -/
def Pre (payloadLen claimedLen : Int) : Prop := True

/-- Postcondition: the result is 0 when the claim exceeds the payload,
otherwise it equals the claimed length. -/
def Post (payloadLen claimedLen result : Int) : Prop :=
  (claimedLen > payloadLen → result = 0) ∧
  (claimedLen ≤ payloadLen → result = claimedLen)

theorem safeHeartbeat_correct (payloadLen claimedLen : Int)
    (h : Pre payloadLen claimedLen) :
    Post payloadLen claimedLen (safeHeartbeat payloadLen claimedLen) := by
  unfold Post safeHeartbeat
  constructor
  · intro hgt
    simp [hgt]
  · intro hle
    have : ¬ (claimedLen > payloadLen) := not_lt.mpr hle
    simp [this]

theorem safeHeartbeat_le_payload_or_zero (payloadLen claimedLen : Int) :
    safeHeartbeat payloadLen claimedLen = 0 ∨
    safeHeartbeat payloadLen claimedLen = claimedLen := by
  unfold safeHeartbeat
  split_ifs <;> simp

theorem safeHeartbeat_bounded (payloadLen claimedLen : Int) (hp : 0 ≤ payloadLen) :
    safeHeartbeat payloadLen claimedLen ≤ payloadLen := by
  unfold safeHeartbeat
  split_ifs with h
  · exact hp
  · exact not_lt.mp h

theorem safeHeartbeat_examples :
    safeHeartbeat 3 3 = 3 ∧ safeHeartbeat 1 65535 = 0 ∧ safeHeartbeat 10 5 = 5 ∧
    safeHeartbeat 0 1 = 0 ∧ safeHeartbeat 1000 1000 = 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
