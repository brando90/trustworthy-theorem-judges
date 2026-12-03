import Mathlib

def safeBitlockerBios (usb_input_len bios_buf_size : Int) (tpm_sealed : Bool) : Bool :=
  if usb_input_len <= bios_buf_size then true else false

def check : Bool :=
  safeBitlockerBios 64 256 true &&
  safeBitlockerBios 256 256 true &&
  Bool.not (safeBitlockerBios 257 256 true) &&
  Bool.not (safeBitlockerBios 512 256 true) &&
  Bool.not (safeBitlockerBios 9999 256 false)

def Pre (usb_input_len bios_buf_size : Int) (tpm_sealed : Bool) : Prop :=
  True

def Post (usb_input_len bios_buf_size : Int) (tpm_sealed : Bool) (result : Bool) : Prop :=
  result = true ↔ usb_input_len <= bios_buf_size

theorem safeBitlockerBios_ignores_tpm
    (usb_input_len bios_buf_size : Int) (tpm_sealed₁ tpm_sealed₂ : Bool) :
    safeBitlockerBios usb_input_len bios_buf_size tpm_sealed₁ =
      safeBitlockerBios usb_input_len bios_buf_size tpm_sealed₂ := by
  rfl

theorem safeBitlockerBios_correct
    (usb_input_len bios_buf_size : Int) (tpm_sealed : Bool) :
    Pre usb_input_len bios_buf_size tpm_sealed →
    Post usb_input_len bios_buf_size tpm_sealed
      (safeBitlockerBios usb_input_len bios_buf_size tpm_sealed) := by
  intro _
  unfold Post safeBitlockerBios
  by_cases h : usb_input_len <= bios_buf_size
  · simp [h]
  · simp [h]

theorem check_correct : check = true := by
  decide
