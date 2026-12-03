import Mathlib

/-- Shift a character by `k` within the lowercase alphabet (Python-style non-negative mod). -/
def shiftChar (k : Int) (c : Char) : Char :=
  Char.ofNat ((((c.toNat : Int) + k - 97) % 26 + 97).toNat)

def encode_shift (s : String) : String :=
  String.mk (s.toList.map (shiftChar 5))

def decode_shift (s : String) : String :=
  String.mk (s.toList.map (shiftChar (-5)))

def Pre (s : String) : Prop :=
  ∀ c ∈ s.toList, 97 ≤ c.toNat ∧ c.toNat ≤ 122

def Post (s r : String) : Prop :=
  List.Forall₂ (fun a b => 97 ≤ b.toNat ∧ b.toNat ≤ 122 ∧
      b.toNat - 97 = (a.toNat - 97 + 5) % 26) s.toList r.toList

lemma shift_toNat (k : Int) (c : Char) :
    (shiftChar k c).toNat = (((c.toNat : Int) + k - 97) % 26 + 97).toNat := by
  unfold shiftChar
  have hv : Nat.isValidChar ((((c.toNat : Int) + k - 97) % 26 + 97).toNat) := by
    first
      | exact Or.inl (by omega)
      | exact Nat.isValidChar.below (by omega)
      | (left; omega)
  generalize ((((c.toNat : Int) + k - 97) % 26 + 97).toNat) = n at hv ⊢
  first
    | (rw [Char.ofNat, dif_pos hv]; rfl)
    | (simp [Char.ofNat, hv]; rfl)
    | simp [Char.toNat_ofNat, hv]
    | simp [Char.ofNat, hv, Char.toNat]

lemma enc_char (c : Char) (h : 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    97 ≤ (shiftChar 5 c).toNat ∧ (shiftChar 5 c).toNat ≤ 122 ∧
      (shiftChar 5 c).toNat - 97 = (c.toNat - 97 + 5) % 26 := by
  rw [shift_toNat]
  omega

lemma dec_enc_char (c : Char) (h : 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    shiftChar (-5) (shiftChar 5 c) = c := by
  have key : (shiftChar (-5) (shiftChar 5 c)).toNat = c.toNat := by
    rw [shift_toNat (-5) (shiftChar 5 c), shift_toNat 5 c]
    omega
  first
    | exact Char.toNat_inj.1 key
    | exact Char.eq_of_val_eq (UInt32.eq_of_toNat_eq key)
    | (apply Char.ext; apply UInt32.eq_of_toNat_eq; exact key)

lemma dec_enc_list (l : List Char) (h : ∀ c ∈ l, 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    (l.map (shiftChar 5)).map (shiftChar (-5)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons]
    rw [dec_enc_char a (h a (by simp)), ih (fun c hc => h c (by simp [hc]))]

lemma forall2_enc (l : List Char) (h : ∀ c ∈ l, 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    List.Forall₂ (fun a b => 97 ≤ b.toNat ∧ b.toNat ≤ 122 ∧
      b.toNat - 97 = (a.toNat - 97 + 5) % 26) l (l.map (shiftChar 5)) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a t ih =>
    simp only [List.map_cons]
    exact List.Forall₂.cons (enc_char a (h a (by simp)))
      (ih (fun c hc => h c (by simp [hc])))

theorem encode_shift_correct (s : String) (h : Pre s) :
    Post s (encode_shift s) ∧ decode_shift (encode_shift s) = s := by
  obtain ⟨l⟩ := s
  have h' : ∀ c ∈ l, 97 ≤ c.toNat ∧ c.toNat ≤ 122 := h
  constructor
  · exact forall2_enc l h'
  · show String.mk ((l.map (shiftChar 5)).map (shiftChar (-5))) = String.mk l
    rw [dec_enc_list l h']

theorem encode_shift_length (s : String) :
    (encode_shift s).toList.length = s.toList.length := by
  obtain ⟨l⟩ := s
  show (l.map (shiftChar 5)).length = l.length
  simp

theorem encode_shift_empty : encode_shift "" = "" := by
  rfl

theorem decode_shift_empty : decode_shift "" = "" := by
  rfl
