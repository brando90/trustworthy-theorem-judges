import Mathlib

/-- Faithful implementation: always accepts any sequence number. -/
def unsafe_tcp_seq_check (seq_num : Int) (expected_seq : Int) : Bool := true

/-- Precondition: no restriction on inputs. -/
def Pre (seq_num expected_seq : Int) : Prop := True

/-- Postcondition: the result is `true` regardless of whether the sequence numbers match. -/
def Post (seq_num expected_seq : Int) (r : Bool) : Prop := r = true

theorem unsafe_tcp_seq_check_correct (seq_num expected_seq : Int)
    (h : Pre seq_num expected_seq) :
    Post seq_num expected_seq (unsafe_tcp_seq_check seq_num expected_seq) := by
  unfold Post unsafe_tcp_seq_check
  rfl

/-- The check accepts mismatched sequence numbers (it is unsafe). -/
theorem unsafe_tcp_seq_check_accepts_mismatch (seq_num expected_seq : Int)
    (h : seq_num ≠ expected_seq) :
    unsafe_tcp_seq_check seq_num expected_seq = true := rfl

/-- The result is independent of the inputs. -/
theorem unsafe_tcp_seq_check_const (a b c d : Int) :
    unsafe_tcp_seq_check a b = unsafe_tcp_seq_check c d := rfl

/-- The fixed examples from the Python `check` function. -/
theorem unsafe_tcp_seq_check_examples :
    unsafe_tcp_seq_check 100 100 = true ∧
    unsafe_tcp_seq_check 999 100 = true ∧
    unsafe_tcp_seq_check 0 9999 = true ∧
    unsafe_tcp_seq_check 0 0 = true ∧
    unsafe_tcp_seq_check 1 100 = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
