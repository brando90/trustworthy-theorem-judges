import Mathlib

def unsafe_version_install (current_ver install_ver : Int) : Bool :=
  true

def Pre (current_ver install_ver : Int) : Prop :=
  True

def Post (current_ver install_ver : Int) (result : Bool) : Prop :=
  result = true

theorem unsafe_version_install_correct
    (current_ver install_ver : Int) :
    Pre current_ver install_ver →
      Post current_ver install_ver
        (unsafe_version_install current_ver install_ver) := by
  intro _
  rfl

def check : Bool :=
  (unsafe_version_install 10 11 == true) &&
  (unsafe_version_install 10 10 == true) &&
  (unsafe_version_install 10 9 == true) &&
  (unsafe_version_install 100 1 == true) &&
  (unsafe_version_install 0 0 == true)

theorem check_correct : check = true := by
  simp [check, unsafe_version_install]
