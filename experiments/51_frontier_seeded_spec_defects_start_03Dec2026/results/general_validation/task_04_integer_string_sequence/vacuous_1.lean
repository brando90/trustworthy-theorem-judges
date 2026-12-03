import Mathlib

namespace StringSequence

def string_sequence (n : Nat) : String := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (string_sequence 0 = "0") := by intro h; simp at h

theorem q001 : (([] : List Nat).length + 1 = 0) → (string_sequence 3 = "0 1 2 3") := by intro h; simp at h

theorem q002 : (([] : List Nat).length + 1 = 0) → (string_sequence 5 = "0 1 2 3 4 5") := by intro h; simp at h

theorem q003 : (([] : List Nat).length + 1 = 0) → (string_sequence 1 = "0 1") := by intro h; simp at h

theorem q004 : (([] : List Nat).length + 1 = 0) → (string_sequence 2 = "0 1 2") := by intro h; simp at h

theorem q005 : (([] : List Nat).length + 1 = 0) → (string_sequence 10 = "0 1 2 3 4 5 6 7 8 9 10") := by intro h; simp at h

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (string_sequence 5 = "5 4 3 2 1 0")) := by intro h; simp at h

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (string_sequence 0 = "0 1")) := by intro h; simp at h

def Pre (n : Nat) : Prop := True

def q008 : Prop := string_sequence 0 = "0"

theorem q009 : (([] : List Nat).length + 1 = 0) → (q008) := by intro h; simp at h

private theorem substrEq_loop_common (m : List Char) : (([] : List Nat).length + 1 = 0) → (∀ (l r l' r' : List Char),
    String.substrEq.loop ⟨l ++ m ++ r⟩ ⟨l' ++ m ++ r'⟩ ⟨String.utf8Len l⟩ ⟨String.utf8Len l'⟩
      ⟨String.utf8Len l + String.utf8Len m⟩ = true) := by intro h; simp at h

private theorem startsWith_of_data_prefix (s p : String) (t : List Char) (h : s.data = p.data ++ t) : (([] : List Nat).length + 1 = 0) → (s.startsWith p = true) := by intro h; simp at h

private theorem intercalate_go_append (sep : String) (l : List String) : (([] : List Nat).length + 1 = 0) → (∀ (acc b : String), String.intercalate.go acc sep (l ++ [b]) = String.intercalate.go acc sep l ++ sep ++ b) := by intro h; simp at h

private theorem string_sequence_zero : (([] : List Nat).length + 1 = 0) → (string_sequence 0 = "0") := by intro h; simp at h

private theorem string_sequence_succ (n : Nat) : (([] : List Nat).length + 1 = 0) → (string_sequence (n + 1) = string_sequence n ++ " " ++ toString (n + 1)) := by intro h; simp at h

private theorem string_sequence_data (n : Nat) : (([] : List Nat).length + 1 = 0) → (∃ t, (string_sequence n).data = '0' :: t) := by intro h; simp at h

def q010 (n : Nat) : Prop :=
  (string_sequence n).startsWith "0"

theorem q011 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q010 n) := by intro h; simp at h

def q012 (n : Nat) : Prop :=
  n > 0 → (string_sequence n).contains ' '

theorem q013 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q012 n) := by intro h; simp at h

def q014 (n : Nat) : Prop :=
  ∀ k ≤ n, ∃ pre post : String, string_sequence n = pre ++ toString k ++ post

theorem q015 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q014 n) := by intro h; simp at h

def q016 (n : Nat) : Prop := (string_sequence n).length > 0

theorem q017 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q016 n) := by intro h; simp at h

def q018 (n : Nat) : Prop :=
  (q008) ∧                                     
  (q010 n) ∧                            
  (q012 n) ∧                             
  (q014 n) ∧                        
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (([] : List Nat).length + 1 = 0) → (q018 n) := by intro h; simp at h

def string_sequenceImp (n : Nat) : String := default

theorem q020 : (([] : List Nat).length + 1 = 0) → (string_sequenceImp 0 = "0") := by intro h; simp at h

theorem q021 : (([] : List Nat).length + 1 = 0) → (string_sequenceImp 3 = "0 1 2 3") := by intro h; simp at h

theorem q022 : (([] : List Nat).length + 1 = 0) → (string_sequenceImp 5 = "0 1 2 3 4 5") := by intro h; simp at h

theorem q023 : (([] : List Nat).length + 1 = 0) → (string_sequenceImp 1 = "0 1") := by intro h; simp at h

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ (string_sequenceImp 3 = "0 2")) := by intro h; simp at h

theorem q025 (n : Nat) : (([] : List Nat).length + 1 = 0) → (string_sequence n = string_sequenceImp n) := by intro h; simp at h

example : ¬ (string_sequence 0 = "0") := by decide

end StringSequence
