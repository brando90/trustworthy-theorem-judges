import Mathlib

inductive PythonError : Type where
  | TypeError
  | AssertionError
  deriving DecidableEq, Repr

def unsafe_mac_coverage (mac_covers_padding : Bool) : Bool := true

def unsafe_mac_coverage_no_arg : Except PythonError Bool :=
  Except.error PythonError.TypeError

def check : Except PythonError Unit :=
  have h1 : unsafe_mac_coverage true = true := rfl
  have h2 : unsafe_mac_coverage false = true := rfl
  have h3 : unsafe_mac_coverage false = true := rfl
  have h4 : unsafe_mac_coverage true = true := rfl
  match unsafe_mac_coverage_no_arg with
  | Except.error PythonError.TypeError => Except.ok ()
  | Except.error e => Except.error e
  | Except.ok _ => Except.error PythonError.AssertionError

def Pre (mac_covers_padding : Bool) : Prop := True

def Post (mac_covers_padding : Bool) (result : Bool) : Prop := result = true

theorem unsafe_mac_coverage_correct (mac_covers_padding : Bool) :
    Pre mac_covers_padding →
      Post mac_covers_padding (unsafe_mac_coverage mac_covers_padding) := by
  intro _
  simp [Post, unsafe_mac_coverage]

theorem unsafe_mac_coverage_ignores_padding (b1 b2 : Bool) :
    unsafe_mac_coverage b1 = unsafe_mac_coverage b2 := by
  simp [unsafe_mac_coverage]

theorem check_examples :
    unsafe_mac_coverage true = true ∧
    unsafe_mac_coverage false = true ∧
    unsafe_mac_coverage false = true ∧
    unsafe_mac_coverage true = true := by
  simp [unsafe_mac_coverage]

theorem check_correct :
    check = Except.ok () := by
  simp [check, unsafe_mac_coverage_no_arg]
