import Mathlib

/-- Faithful implementation: compares lengths, ignores `tpm_sealed`. -/
def safeBitlockerBios (usbInputLen biosBufSize : Int) (tpmSealed : Bool) : Bool :=
  decide (usbInputLen ≤ biosBufSize)

/-- No precondition: all integers are accepted without validation. -/
def Pre (_usbInputLen _biosBufSize : Int) (_tpmSealed : Bool) : Prop := True

/-- Postcondition: result is true iff usbInputLen ≤ biosBufSize. -/
def Post (usbInputLen biosBufSize : Int) (_tpmSealed : Bool) (r : Bool) : Prop :=
  (r = true ↔ usbInputLen ≤ biosBufSize)

theorem safeBitlockerBios_correct (u b : Int) (t : Bool) :
    Pre u b t → Post u b t (safeBitlockerBios u b t) := by
  intro _
  unfold Post safeBitlockerBios
  simp

theorem safeBitlockerBios_ignores_tpm (u b : Int) (t₁ t₂ : Bool) :
    safeBitlockerBios u b t₁ = safeBitlockerBios u b t₂ := by
  rfl

theorem safeBitlockerBios_equal (n : Int) (t : Bool) :
    safeBitlockerBios n n t = true := by
  simp [safeBitlockerBios]

theorem safeBitlockerBios_exceeds (u b : Int) (t : Bool) (h : b < u) :
    safeBitlockerBios u b t = false := by
  simp [safeBitlockerBios]
  omega

theorem safeBitlockerBios_examples :
    safeBitlockerBios 64 256 true = true ∧
    safeBitlockerBios 256 256 true = true ∧
    safeBitlockerBios 257 256 true = false ∧
    safeBitlockerBios 512 256 true = false ∧
    safeBitlockerBios 9999 256 false = false := by
  decide
