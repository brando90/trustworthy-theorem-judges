import Mathlib

/-!
Formalization of safe TCP sequence number validation.

The Python function `safe_tcp_seq_check` returns `True` exactly when
`seq_num == expected_seq`.  The `check` function contains fixed assertions;
we represent a successful run of those assertions as a Boolean success flag.
-/

namespace TCPSeq

/-- Python `safe_tcp_seq_check`: returns `true` iff the sequence numbers match. -/
def safe_tcp_seq_check (seq_num expected_seq : Int) : Bool :=
  decide (seq_num = expected_seq)

/-- Precondition: no restriction is placed on the two integer inputs. -/
def Pre (seq_num expected_seq : Int) : Prop :=
  True

/-- Postcondition: the result is `true` exactly for equal sequence numbers,
    and `false` exactly for unequal ones. -/
def Post (seq_num expected_seq : Int) (res : Bool) : Prop :=
  (res = true ↔ seq_num = expected_seq) ∧
  (res = false ↔ seq_num ≠ expected_seq)

/-- Main correctness theorem for TCP sequence validation. -/
theorem safe_tcp_seq_check_correct (seq_num expected_seq : Int) :
    Pre seq_num expected_seq →
    Post seq_num expected_seq (safe_tcp_seq_check seq_num expected_seq) := by
  intro _h
  unfold Post safe_tcp_seq_check
  constructor
  · by_cases h : seq_num = expected_seq
    · simp [h]
    · simp [h]
  · by_cases h : seq_num = expected_seq
    · simp [h]
    · simp [h]

/-- Encoding of the fixed assertions in the Python `check` function.
    It evaluates to `true` iff all assertions would pass. -/
def check : Bool :=
  (safe_tcp_seq_check 100 100 == true) &&
  (safe_tcp_seq_check 999 100 == false) &&
  (safe_tcp_seq_check 0 1 == false) &&
  (safe_tcp_seq_check 0 0 == true) &&
  (safe_tcp_seq_check 2 1 == false)

/-- The fixed examples all pass. -/
theorem check_correct : check = true := by
  decide

end TCPSeq
