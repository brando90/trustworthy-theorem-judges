import Mathlib

/-- Faithful implementation: the smaller of the two integers. -/
def unsafe_cipher_downgrade (client_offered_cipher server_max_cipher : Int) : Int :=
  min client_offered_cipher server_max_cipher

/-- Precondition: any integers are accepted (negative values included). -/
def Pre (client_offered_cipher server_max_cipher : Int) : Prop := True

/-- Postcondition: result is a lower bound of both arguments and equals one of them. -/
def Post (client_offered_cipher server_max_cipher result : Int) : Prop :=
  result ≤ client_offered_cipher ∧ result ≤ server_max_cipher ∧
  (result = client_offered_cipher ∨ result = server_max_cipher)

theorem unsafe_cipher_downgrade_correct (c s : Int) (h : Pre c s) :
    Post c s (unsafe_cipher_downgrade c s) := by
  unfold Post unsafe_cipher_downgrade
  refine ⟨min_le_left _ _, min_le_right _ _, ?_⟩
  rcases le_total c s with h | h
  · left; exact min_eq_left h
  · right; exact min_eq_right h

theorem unsafe_cipher_downgrade_comm (c s : Int) :
    unsafe_cipher_downgrade c s = unsafe_cipher_downgrade s c := by
  unfold unsafe_cipher_downgrade
  exact min_comm _ _

theorem unsafe_cipher_downgrade_greatest (c s r : Int) (h1 : r ≤ c) (h2 : r ≤ s) :
    r ≤ unsafe_cipher_downgrade c s := by
  unfold unsafe_cipher_downgrade
  exact le_min h1 h2

theorem unsafe_cipher_downgrade_examples :
    unsafe_cipher_downgrade 4 4 = 4 ∧
    unsafe_cipher_downgrade 1 4 = 1 ∧
    unsafe_cipher_downgrade 4 2 = 2 ∧
    unsafe_cipher_downgrade 3 3 = 3 ∧
    unsafe_cipher_downgrade 0 4 = 0 := by
  unfold unsafe_cipher_downgrade
  decide
