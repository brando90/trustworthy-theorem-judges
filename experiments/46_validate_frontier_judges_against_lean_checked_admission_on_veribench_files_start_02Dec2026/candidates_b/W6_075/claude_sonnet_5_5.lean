import Mathlib

/-- Faithful implementation: previous ISN plus 64, connection id ignored. -/
def unsafe_tcp_isn (prev_isn : Int) (connection_id : Int) : Int :=
  prev_isn + 64

/-- The Python `check` function as a Boolean. -/
def check (candidate : Int → Int → Int) : Bool :=
  decide (candidate 1000 1 = 1064) &&
  decide (candidate 5000 10 = 5064) &&
  decide (candidate 0 0 = 64) &&
  decide (candidate 100 0 = 164) &&
  decide (candidate 4294967196 1 = 4294967260)

/-- Precondition: no restriction on inputs (Python ints are unbounded). -/
def Pre (prev_isn : Int) (connection_id : Int) : Prop := True

/-- Postcondition: result is previous ISN plus 64. -/
def Post (prev_isn : Int) (connection_id : Int) (result : Int) : Prop :=
  result = prev_isn + 64

theorem unsafe_tcp_isn_correct (prev_isn connection_id : Int)
    (h : Pre prev_isn connection_id) :
    Post prev_isn connection_id (unsafe_tcp_isn prev_isn connection_id) := by
  unfold Post unsafe_tcp_isn
  rfl

/-- The connection identifier is ignored. -/
theorem unsafe_tcp_isn_ignores_connection (p c₁ c₂ : Int) :
    unsafe_tcp_isn p c₁ = unsafe_tcp_isn p c₂ := by
  unfold unsafe_tcp_isn
  rfl

/-- Predictability: the difference between result and previous ISN is always 64. -/
theorem unsafe_tcp_isn_predictable (p c : Int) :
    unsafe_tcp_isn p c - p = 64 := by
  unfold unsafe_tcp_isn
  omega

/-- Successive ISNs differ by exactly 128 after two steps. -/
theorem unsafe_tcp_isn_two_steps (p c₁ c₂ : Int) :
    unsafe_tcp_isn (unsafe_tcp_isn p c₁) c₂ = p + 128 := by
  unfold unsafe_tcp_isn
  omega

/-- The fixed examples pass. -/
theorem check_unsafe_tcp_isn : check unsafe_tcp_isn = true := by
  unfold check unsafe_tcp_isn
  decide
