import Mathlib

/-- Faithful implementation: always approves the request. -/
def unsafe_version_install (current_ver install_ver : Int) : Bool := true

/-- Precondition: no constraints on the inputs. -/
def Pre (current_ver install_ver : Int) : Prop := True

/-- Postcondition: the result is `true` for every input, whether or not
    install_ver is newer than current_ver. -/
def Post (current_ver install_ver : Int) (r : Bool) : Prop := r = true

theorem unsafe_version_install_correct (c i : Int) (h : Pre c i) :
    Post c i (unsafe_version_install c i) := by
  unfold Post unsafe_version_install
  rfl

/-- Approves even downgrades. -/
theorem unsafe_version_install_approves_downgrade (c i : Int) (h : i < c) :
    unsafe_version_install c i = true := rfl

/-- Approves upgrades. -/
theorem unsafe_version_install_approves_upgrade (c i : Int) (h : c < i) :
    unsafe_version_install c i = true := rfl

/-- The function is constant. -/
theorem unsafe_version_install_const (a b c d : Int) :
    unsafe_version_install a b = unsafe_version_install c d := rfl

/-- Fixed examples from the Python `check`. -/
theorem unsafe_version_install_examples :
    unsafe_version_install 10 11 = true ∧
    unsafe_version_install 10 10 = true ∧
    unsafe_version_install 10 9 = true ∧
    unsafe_version_install 100 1 = true ∧
    unsafe_version_install 0 0 = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
