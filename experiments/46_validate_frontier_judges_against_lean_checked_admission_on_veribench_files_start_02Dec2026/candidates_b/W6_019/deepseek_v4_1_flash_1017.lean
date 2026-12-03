import Mathlib

/-- Return the supplied signature-validity flag unchanged, ignoring both ECID arguments. -/
def unsafe_boot_ecid (signature_valid : Bool) (firmware_ecid : Int) (device_ecid : Int) : Bool :=
  signature_valid

/-- Run the fixed examples from the Python test harness.
Returns `true` iff all candidate observations match the expected values. -/
def check (candidate : Bool → Int → Int → Bool) : Bool :=
  (candidate true 43981 43981 == true) &&
  (candidate true 4369 43981 == true) &&
  (candidate false 43981 43981 == false) &&
  (candidate false 4369 43981 == false) &&
  (candidate true 0 65535 == true)

/-- The intended precondition for `unsafe_boot_ecid`: there are no restrictions on inputs. -/
def Pre (signature_valid : Bool) (firmware_ecid : Int) (device_ecid : Int) : Prop :=
  True

/-- The intended postcondition for `unsafe_boot_ecid`: the result is exactly the supplied
signature-validity flag, so both ECID arguments are ignored. -/
def Post (signature_valid : Bool) (firmware_ecid : Int) (device_ecid : Int) (result : Bool) : Prop :=
  result = signature_valid

/-- Main correctness theorem for `unsafe_boot_ecid`. -/
theorem unsafe_boot_ecid_correct
    (signature_valid : Bool) (firmware_ecid : Int) (device_ecid : Int) :
    Pre signature_valid firmware_ecid device_ecid →
    Post signature_valid firmware_ecid device_ecid
      (unsafe_boot_ecid signature_valid firmware_ecid device_ecid) := by
  intro _h
  simp [Pre, Post, unsafe_boot_ecid]

/-- The result depends only on `signature_valid`, not on either ECID. -/
theorem unsafe_boot_ecid_ignores_ecids
    (signature_valid : Bool)
    (firmware_ecid₁ device_ecid₁ firmware_ecid₂ device_ecid₂ : Int) :
    unsafe_boot_ecid signature_valid firmware_ecid₁ device_ecid₁ =
      unsafe_boot_ecid signature_valid firmware_ecid₂ device_ecid₂ := by
  rfl

/-- The function returns the supplied boolean flag unchanged. -/
theorem unsafe_boot_ecid_returns_flag
    (signature_valid : Bool) (firmware_ecid device_ecid : Int) :
    unsafe_boot_ecid signature_valid firmware_ecid device_ecid = signature_valid := by
  rfl

/-- The fixed test suite in `check` passes for `unsafe_boot_ecid`. -/
theorem check_unsafe_boot_ecid_correct :
    check unsafe_boot_ecid = true := by
  simp [check, unsafe_boot_ecid]

/-- Explicit statement of all fixed examples from the Python harness. -/
theorem check_examples_pass :
    unsafe_boot_ecid true 43981 43981 = true ∧
    unsafe_boot_ecid true 4369 43981 = true ∧
    unsafe_boot_ecid false 43981 43981 = false ∧
    unsafe_boot_ecid false 4369 43981 = false ∧
    unsafe_boot_ecid true 0 65535 = true := by
  simp [unsafe_boot_ecid]
