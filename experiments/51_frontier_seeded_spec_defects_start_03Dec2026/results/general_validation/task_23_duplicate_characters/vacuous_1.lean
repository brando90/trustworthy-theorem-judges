import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (duplicateChars "abc" = "aabbcc") := by intro h; simp at h

theorem q001 : (([] : List Nat).length + 1 = 0) → (duplicateChars "" = "") := by intro h; simp at h

theorem q002 : (([] : List Nat).length + 1 = 0) → (duplicateChars "!a " = "!!aa  ") := by intro h; simp at h

theorem q003 : (([] : List Nat).length + 1 = 0) → (duplicateChars "x" = "xx") := by intro h; simp at h

theorem q004 : (([] : List Nat).length + 1 = 0) → (duplicateChars "hello" = "hheelllloo") := by intro h; simp at h

theorem q005 : (([] : List Nat).length + 1 = 0) → (duplicateChars "123" = "112233") := by intro h; simp at h

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (duplicateChars "test").length = "test".length) := by intro h; simp at h

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ ((duplicateChars "ab").length < 2 * "ab".length)) := by intro h; simp at h

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : (([] : List Nat).length + 1 = 0) → (q008) := by intro h; simp at h

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : (([] : List Nat).length + 1 = 0) → ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) := by intro h; simp at h

theorem q011 (s : String) : (([] : List Nat).length + 1 = 0) → (q010 s) := by intro h; simp at h

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : (([] : List Nat).length + 1 = 0) → (q012 c) := by intro h; simp at h

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : (([] : List Nat).length + 1 = 0) → (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) := by intro h; simp at h

theorem q015 (s : String) : (([] : List Nat).length + 1 = 0) → (q014 s) := by intro h; simp at h

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : (([] : List Nat).length + 1 = 0) → (q016 s) := by intro h; simp at h

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : (([] : List Nat).length + 1 = 0) → (q018 s) := by intro h; simp at h

def duplicateCharsImp (s : String) : String := default

theorem q020 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "abc" = "aabbcc") := by intro h; simp at h

theorem q021 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "" = "") := by intro h; simp at h

theorem q022 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "!a " = "!!aa  ") := by intro h; simp at h

theorem q023 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "x" = "xx") := by intro h; simp at h

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ ((duplicateCharsImp "hello").length % 2 = 1)) := by intro h; simp at h

private theorem dup_foldr_eq_foldl_push (cs : List Char) : (([] : List Nat).length + 1 = 0) → (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") := by intro h; simp at h

theorem q025 (s : String) : (([] : List Nat).length + 1 = 0) → (duplicateChars s = duplicateCharsImp s) := by intro h; simp at h

example : ¬ (duplicateChars "abc" = "aabbcc") := by decide

end DuplicateChars
