import Mathlib

/-- Predictable TCP initial sequence number: the previous ISN plus 64.
The connection identifier is ignored. -/
def unsafe_tcp_isn (prev_isn : Int) (_connection_id : Int) : Int :=
  prev_isn + 64

/-- The fixed-example test harness from the Python program.
It returns `true` exactly when all assertions pass. -/
def check (candidate : Int → Int → Int) : Bool :=
  decide (
    candidate 1000 1 = 1064 ∧
    candidate 5000 10 = 5064 ∧
    candidate 0 0 = 64 ∧
    candidate 100 0 = 164 ∧
    candidate 4294967196 1 = 4294967260
  )

/-- No restriction is placed on the inputs. -/
def Pre (prev_isn : Int) (_connection_id : Int) : Prop :=
  True

/-- The result is the previous initial sequence number plus 64. -/
def Post (prev_isn : Int) (_connection_id result : Int) : Prop :=
  result = prev_isn + 64

/-- The connection identifier has no effect on the generated ISN. -/
theorem unsafe_tcp_isn_ignores_connection_id (prev_isn c1 c2 : Int) :
    unsafe_tcp_isn prev_isn c1 = unsafe_tcp_isn prev_isn c2 := by
  rfl

/-- Main correctness theorem for the unsafe TCP ISN generator. -/
theorem unsafe_tcp_isn_correct (prev_isn connection_id : Int) :
    Pre prev_isn connection_id →
    Post prev_isn connection_id (unsafe_tcp_isn prev_isn connection_id) := by
  intro _
  simp [Post, unsafe_tcp_isn]

/-- The provided implementation passes the fixed-example checks. -/
theorem check_unsafe_tcp_isn :
    check unsafe_tcp_isn = true := by
  unfold check unsafe_tcp_isn
  rw [decide_eq_true_iff]
  omega
