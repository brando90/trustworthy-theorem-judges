import Mathlib

theorem q000 : testEq (b32encode_imp (toBytes "")) "" := sorry

theorem q001 : testEq (b32encode_imp (toBytes "f")) "MY======" := sorry

theorem q002 : testEq (b32encode_imp (toBytes "fo")) "MZXQ====" := sorry

theorem q003 : testEq (b32encode_imp (toBytes "foo")) "MZXW6===" := sorry

theorem q004 : testEq (b32encode_imp (toBytes "foobar")) "MZXW6YTBOI======" := sorry

def Pre : Prop := True

def q005 (data : List UInt8) : Prop := ¬ (¬ (let len := data.length
  let blocks := (len + 4) / 5
  (b32encode_func data).length = blocks * 8) ∨ False)

private theorem chunk_length (chunk : List UInt8) : (encodeChunk_func chunk).length = 8 := sorry

private theorem loop_length (data : List UInt8) (acc : List Char) :
    (b32loop data acc).length = acc.length + ((data.length + 4) / 5) * 8 := sorry

theorem q006 (data : List UInt8) : q005 data := sorry

def Post (data : List UInt8) : Prop := q005 data

theorem q007 (data : List UInt8) (h : Pre) : Post data := sorry

private theorem pack_eq (a b c d e : UInt8) :
    (a.toNat <<< 32) ||| (b.toNat <<< 24) ||| (c.toNat <<< 16) |||
      (d.toNat <<< 8) ||| e.toNat =
    (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) * 256 + e.toNat := sorry

private theorem mask_eq (n : Nat) : n &&& 31 = n % 32 := sorry

private theorem appendChunk_eq (d : List UInt8) (res : String) (h : d ≠ []) :
    appendChunk d res = String.mk (res.data ++ encodeChunk_func (d.take 5)) := sorry

private theorem byteArray_loop (data : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop data i acc = acc.reverse ++ data.data.toList.drop i := sorry

private theorem byteArray_toList (data : ByteArray) : data.toList = data.data.toList := sorry

private theorem read_byte (data : ByteArray) (i j : Nat) :
    (if i + j < data.size then data[i+j]!.toNat else 0) =
      (data.data.toList.drop i)[j]!.toNat := sorry

private theorem impStep_eq (data : ByteArray) (i : Nat) (res : String) :
    impStep data i res = appendChunk (data.data.toList.drop i) res := sorry

private theorem impLoop_eq (data : ByteArray)
    (f : Nat → MProd Nat String → Id (ForInStep (MProd Nat String)))
    (hf : ∀ k i res, i < data.size →
      f k ⟨i, res⟩ = .yield ⟨i + 5, impStep data i res⟩)
    (l : List Nat) (i : Nat) (res : String)
    (h : l.length = (data.size - i + 4) / 5) :
    (forIn l ⟨i, res⟩ f).snd = String.mk (b32loop (data.data.toList.drop i) res.data) := sorry

theorem q008 (data : ByteArray) :
  b32encode_imp data = b32encode_func data.toList := sorry
