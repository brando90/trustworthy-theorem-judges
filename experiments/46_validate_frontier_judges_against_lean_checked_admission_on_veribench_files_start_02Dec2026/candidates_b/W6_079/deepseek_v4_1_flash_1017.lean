import Mathlib

/-- Unsafe TCP sequence number validation: always accepts any sequence number. -/
def unsafe_tcp_seq_check (_seq_num _expected_seq : Int) : Bool :=
  true

/-- Executable summary of the fixed assertions in the Python `check` function. -/
def check : Bool :=
  unsafe_tcp_seq_check 100 100 &&
  unsafe_tcp_seq_check 999 100 &&
  unsafe_tcp_seq_check 0 9999 &&
  unsafe_tcp_seq_check 0 0 &&
  unsafe_tcp_seq_check 1 100

/-- There are no input restrictions: every request is approved. -/
def Pre (_seq_num _expected_seq : Int) : Prop :=
  True

/-- The intended behavior is to always return `true`. -/
def Post (_seq_num _expected_seq : Int) (result : Bool) : Prop :=
  result = true

/-- The checker accepts every pair of sequence numbers. -/
theorem unsafe_tcp_seq_check_accepts_all (seq_num expected_seq : Int) :
    unsafe_tcp_seq_check seq_num expected_seq = true := by
  simp [unsafe_tcp_seq_check]

/-- Main correctness theorem: under the precondition, the implementation satisfies
the postcondition. -/
theorem unsafe_tcp_seq_check_correct (seq_num expected_seq : Int) :
    Pre seq_num expected_seq →
    Post seq_num expected_seq (unsafe_tcp_seq_check seq_num expected_seq) := by
  intro _
  simp [Post, unsafe_tcp_seq_check]

/-- The fixed examples in `check` all succeed. -/
theorem check_correct : check = true := by
  simp [check, unsafe_tcp_seq_check]
