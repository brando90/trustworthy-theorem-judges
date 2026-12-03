import Mathlib

/-- Faithful implementation: returns the signature flag, ignoring both ECIDs. -/
def unsafe_boot_ecid (signature_valid : Bool) (firmware_ecid : Int) (device_ecid : Int) : Bool :=
  signature_valid

/-- The fixed examples from the Python `check` function. -/
def check (candidate : Bool → Int → Int → Bool) : Bool :=
  (candidate true 43981 43981 == true) &&
  (candidate true 4369 43981 == true) &&
  (candidate false 43981 43981 == false) &&
  (candidate false 4369 43981 == false) &&
  (candidate true 0 65535 == true)

/-- No precondition. -/
def Pre (_signature_valid : Bool) (_firmware_ecid : Int) (_device_ecid : Int) : Prop := True

/-- Postcondition: result equals the signature flag. -/
def Post (signature_valid : Bool) (_firmware_ecid : Int) (_device_ecid : Int) (result : Bool) : Prop :=
  result = signature_valid

theorem unsafe_boot_ecid_correct (s : Bool) (f d : Int) (h : Pre s f d) :
    Post s f d (unsafe_boot_ecid s f d) := by
  unfold Post unsafe_boot_ecid
  rfl

/-- The ECID values are ignored. -/
theorem unsafe_boot_ecid_ignores_ecid (s : Bool) (f₁ d₁ f₂ d₂ : Int) :
    unsafe_boot_ecid s f₁ d₁ = unsafe_boot_ecid s f₂ d₂ := by
  rfl

/-- Vulnerability: accepts a firmware with mismatched ECID if signature is valid. -/
theorem unsafe_boot_ecid_accepts_mismatch (f d : Int) (h : f ≠ d) :
    unsafe_boot_ecid true f d = true := by
  rfl

theorem check_unsafe_boot_ecid : check unsafe_boot_ecid = true := by
  decide
