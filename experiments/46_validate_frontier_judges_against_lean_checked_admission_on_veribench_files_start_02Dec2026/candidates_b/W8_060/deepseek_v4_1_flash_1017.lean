import Mathlib

abbrev FirmwareHash := List UInt8 → Int → Int

abbrev FirmwareCandidate := FirmwareHash → List UInt8 → Int → Int → Int → Bool

def mod32 (n : Int) : Int := n % ((2 : Int) ^ 32)

def safeFirmwareUpdate
    (hashFn : FirmwareHash)
    (firmware_data : List UInt8)
    (firmware_signature : Int)
    (manufacturer_public_key : Int)
    (firmware_size : Int) : Bool :=
  if firmware_size = 0 then
    false
  else
    firmware_signature == mod32 (hashFn firmware_data manufacturer_public_key)

def check (candidate : FirmwareCandidate) : Bool :=
  candidate (fun _ _ => 4) ([] : List UInt8) 4 7 0 == false &&
  candidate (fun _ _ => 17) [102, 119] 17 5 2 == true &&
  candidate (fun _ _ => 8) [120] 9 3 1 == false &&
  candidate (fun _ _ => 0) [97, 98, 99] 0 11 3 == true &&
  candidate (fun _ _ => 5) [107, 101, 114, 110, 101, 108] (-1) 19 6 == false

def Pre
    (_hashFn : FirmwareHash)
    (_firmware_data : List UInt8)
    (_firmware_signature : Int)
    (_manufacturer_public_key : Int)
    (_firmware_size : Int) : Prop :=
  True

def Post
    (hashFn : FirmwareHash)
    (firmware_data : List UInt8)
    (firmware_signature : Int)
    (manufacturer_public_key : Int)
    (firmware_size : Int)
    (result : Bool) : Prop :=
  (firmware_size = 0 ∧ result = false) ∨
  (firmware_size ≠ 0 ∧
    (result = true ↔
      firmware_signature = mod32 (hashFn firmware_data manufacturer_public_key)))

theorem safeFirmwareUpdate_correct
    (hashFn : FirmwareHash)
    (firmware_data : List UInt8)
    (firmware_signature : Int)
    (manufacturer_public_key : Int)
    (firmware_size : Int) :
    Pre hashFn firmware_data firmware_signature manufacturer_public_key firmware_size →
    Post hashFn firmware_data firmware_signature manufacturer_public_key firmware_size
      (safeFirmwareUpdate hashFn firmware_data firmware_signature manufacturer_public_key firmware_size) := by
  intro _hpre
  unfold Post
  by_cases h : firmware_size = 0
  · left
    exact ⟨h, by simp [safeFirmwareUpdate, h]⟩
  · right
    refine ⟨h, ?_⟩
    simp [safeFirmwareUpdate, h]

theorem check_safeFirmwareUpdate_correct :
    check safeFirmwareUpdate = true := by
  norm_num [check, safeFirmwareUpdate, mod32]
