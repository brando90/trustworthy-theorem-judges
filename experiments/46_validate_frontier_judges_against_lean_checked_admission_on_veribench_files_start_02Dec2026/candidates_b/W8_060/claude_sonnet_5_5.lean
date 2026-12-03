import Mathlib

/-- Python's built-in `hash` on the pair `(firmware_data, manufacturer_public_key)` is modelled
as an arbitrary (abstract) function `hash : List UInt8 → Int → Int`. The result is reduced
modulo `2^32` with Python's `%`, which for a positive modulus is `Int.emod` (always nonnegative). -/
def safeFirmwareUpdate (hash : List UInt8 → Int → Int)
    (firmwareData : List UInt8) (firmwareSignature : Int)
    (manufacturerPublicKey : Int) (firmwareSize : Int) : Bool :=
  if firmwareSize = 0 then
    false
  else
    let expectedSig := hash firmwareData manufacturerPublicKey % (2 ^ 32)
    decide (firmwareSignature = expectedSig)

/-- No precondition: the function is total. -/
def Pre (_hash : List UInt8 → Int → Int)
    (_firmwareData : List UInt8) (_firmwareSignature : Int)
    (_manufacturerPublicKey : Int) (_firmwareSize : Int) : Prop := True

/-- Accept iff the size is nonzero and the signature equals the hash reduced mod `2^32`. -/
def Post (hash : List UInt8 → Int → Int)
    (firmwareData : List UInt8) (firmwareSignature : Int)
    (manufacturerPublicKey : Int) (firmwareSize : Int) (r : Bool) : Prop :=
  r = true ↔ (firmwareSize ≠ 0 ∧
    firmwareSignature = hash firmwareData manufacturerPublicKey % (2 ^ 32))

theorem safe_firmware_update_correct (hash : List UInt8 → Int → Int)
    (firmwareData : List UInt8) (firmwareSignature : Int)
    (manufacturerPublicKey : Int) (firmwareSize : Int)
    (hpre : Pre hash firmwareData firmwareSignature manufacturerPublicKey firmwareSize) :
    Post hash firmwareData firmwareSignature manufacturerPublicKey firmwareSize
      (safeFirmwareUpdate hash firmwareData firmwareSignature manufacturerPublicKey
        firmwareSize) := by
  unfold Post safeFirmwareUpdate
  by_cases hs : firmwareSize = 0 <;> simp [hs]

theorem zero_size_rejected (hash : List UInt8 → Int → Int)
    (firmwareData : List UInt8) (firmwareSignature : Int)
    (manufacturerPublicKey : Int) :
    safeFirmwareUpdate hash firmwareData firmwareSignature manufacturerPublicKey 0 = false := by
  simp [safeFirmwareUpdate]

theorem negative_signature_rejected (hash : List UInt8 → Int → Int)
    (firmwareData : List UInt8) (firmwareSignature : Int)
    (manufacturerPublicKey : Int) (firmwareSize : Int)
    (hn : firmwareSignature < 0) :
    safeFirmwareUpdate hash firmwareData firmwareSignature manufacturerPublicKey
      firmwareSize = false := by
  cases hf : safeFirmwareUpdate hash firmwareData firmwareSignature manufacturerPublicKey
      firmwareSize with
  | false => rfl
  | true =>
    have hp := safe_firmware_update_correct hash firmwareData firmwareSignature
      manufacturerPublicKey firmwareSize trivial
    rw [hf] at hp
    obtain ⟨_, h2⟩ := hp.mp rfl
    have hnn : 0 ≤ hash firmwareData manufacturerPublicKey % (2 ^ 32) :=
      Int.emod_nonneg _ (by norm_num)
    rw [h2] at hn
    exact absurd hn (not_lt.mpr hnn)

theorem accepted_signature_in_range (hash : List UInt8 → Int → Int)
    (firmwareData : List UInt8) (firmwareSignature : Int)
    (manufacturerPublicKey : Int) (firmwareSize : Int)
    (hacc : safeFirmwareUpdate hash firmwareData firmwareSignature manufacturerPublicKey
      firmwareSize = true) :
    0 ≤ firmwareSignature ∧ firmwareSignature < 2 ^ 32 := by
  have hp := safe_firmware_update_correct hash firmwareData firmwareSignature
      manufacturerPublicKey firmwareSize trivial
  rw [hacc] at hp
  obtain ⟨_, h2⟩ := hp.mp rfl
  rw [h2]
  exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

example : safeFirmwareUpdate (fun _ _ => 17) [102, 119] 17 5 2 = true := by
  simp [safeFirmwareUpdate]

example : safeFirmwareUpdate (fun _ _ => 5) [] (-1) 19 6 = false := by
  simp [safeFirmwareUpdate]
