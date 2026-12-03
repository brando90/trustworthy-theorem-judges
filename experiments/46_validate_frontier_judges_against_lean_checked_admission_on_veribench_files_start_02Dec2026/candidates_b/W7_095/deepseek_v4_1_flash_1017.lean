import Mathlib

def unsafe_cipher_downgrade (client_offered_cipher server_max_cipher : Int) : Int :=
  min client_offered_cipher server_max_cipher

def check (candidate : Int → Int → Int) : Bool :=
  (candidate 4 4 == 4) &&
  (candidate 1 4 == 1) &&
  (candidate 4 2 == 2) &&
  (candidate 3 3 == 3) &&
  (candidate 0 4 == 0)

def Pre (client_offered_cipher server_max_cipher : Int) : Prop :=
  True

def Post (client_offered_cipher server_max_cipher result : Int) : Prop :=
  result = min client_offered_cipher server_max_cipher

theorem unsafe_cipher_downgrade_correct
    (client_offered_cipher server_max_cipher : Int) :
    Pre client_offered_cipher server_max_cipher →
      Post client_offered_cipher server_max_cipher
        (unsafe_cipher_downgrade client_offered_cipher server_max_cipher) := by
  intro _
  rfl

theorem unsafe_cipher_downgrade_is_smaller
    (client_offered_cipher server_max_cipher : Int) :
    unsafe_cipher_downgrade client_offered_cipher server_max_cipher ≤
        client_offered_cipher ∧
      unsafe_cipher_downgrade client_offered_cipher server_max_cipher ≤
        server_max_cipher ∧
      (unsafe_cipher_downgrade client_offered_cipher server_max_cipher =
          client_offered_cipher ∨
        unsafe_cipher_downgrade client_offered_cipher server_max_cipher =
          server_max_cipher) := by
  unfold unsafe_cipher_downgrade
  constructor
  · exact min_le_left _ _
  constructor
  · exact min_le_right _ _
  · rcases le_total client_offered_cipher server_max_cipher with hle | hge
    · left
      exact min_eq_left hle
    · right
      exact min_eq_right hge

theorem check_unsafe_cipher_downgrade :
    check unsafe_cipher_downgrade = true := by
  decide
