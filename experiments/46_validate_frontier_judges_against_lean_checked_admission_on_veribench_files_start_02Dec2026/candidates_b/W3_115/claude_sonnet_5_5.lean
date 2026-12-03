import Mathlib

/-- Faithful implementation of the Python function. -/
def safe_tcp_seq_check (seq_num expected_seq : Int) : Bool :=
  decide (seq_num = expected_seq)

/-- Precondition: no constraints on inputs. -/
def Pre (seq_num expected_seq : Int) : Prop := True

/-- Postcondition: result is true exactly when the sequence numbers match. -/
def Post (seq_num expected_seq : Int) (r : Bool) : Prop :=
  (r = true ↔ seq_num = expected_seq)

theorem safe_tcp_seq_check_correct (seq_num expected_seq : Int)
    (h : Pre seq_num expected_seq) :
    Post seq_num expected_seq (safe_tcp_seq_check seq_num expected_seq) := by
  unfold Post safe_tcp_seq_check
  simp

theorem safe_tcp_seq_check_refl (x : Int) : safe_tcp_seq_check x x = true := by
  simp [safe_tcp_seq_check]

theorem safe_tcp_seq_check_ne (a b : Int) (h : a ≠ b) :
    safe_tcp_seq_check a b = false := by
  simp [safe_tcp_seq_check, h]

theorem safe_tcp_seq_check_symm (a b : Int) :
    safe_tcp_seq_check a b = safe_tcp_seq_check b a := by
  unfold safe_tcp_seq_check
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun e => h e.symm
    simp [h, h']

theorem check_examples :
    safe_tcp_seq_check 100 100 = true ∧
    safe_tcp_seq_check 999 100 = false ∧
    safe_tcp_seq_check 0 1 = false ∧
    safe_tcp_seq_check 0 0 = true ∧
    safe_tcp_seq_check 2 1 = false := by
  decide
