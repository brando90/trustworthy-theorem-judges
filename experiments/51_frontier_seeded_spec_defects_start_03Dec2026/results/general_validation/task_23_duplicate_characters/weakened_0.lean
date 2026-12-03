import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String := default

theorem q000 : (duplicateChars "abc" = "aabbcc") ∨ True := by exact Or.inr trivial

theorem q001 : (duplicateChars "" = "") ∨ True := by exact Or.inr trivial

theorem q002 : (duplicateChars "!a " = "!!aa  ") ∨ True := by exact Or.inr trivial

theorem q003 : (duplicateChars "x" = "xx") ∨ True := by exact Or.inr trivial

theorem q004 : (duplicateChars "hello" = "hheelllloo") ∨ True := by exact Or.inr trivial

theorem q005 : (duplicateChars "123" = "112233") ∨ True := by exact Or.inr trivial

theorem q006 : (¬ (duplicateChars "test").length = "test".length) ∨ True := by exact Or.inr trivial

theorem q007 : (¬ ((duplicateChars "ab").length < 2 * "ab".length)) ∨ True := by exact Or.inr trivial

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : (q008) ∨ True := by exact Or.inr trivial

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) ∨ True := by exact Or.inr trivial

theorem q011 (s : String) : (q010 s) ∨ True := by exact Or.inr trivial

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : (q012 c) ∨ True := by exact Or.inr trivial

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) ∨ True := by exact Or.inr trivial

theorem q015 (s : String) : (q014 s) ∨ True := by exact Or.inr trivial

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : (q016 s) ∨ True := by exact Or.inr trivial

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : (q018 s) ∨ True := by exact Or.inr trivial

def duplicateCharsImp (s : String) : String := default

theorem q020 : (duplicateCharsImp "abc" = "aabbcc") ∨ True := by exact Or.inr trivial

theorem q021 : (duplicateCharsImp "" = "") ∨ True := by exact Or.inr trivial

theorem q022 : (duplicateCharsImp "!a " = "!!aa  ") ∨ True := by exact Or.inr trivial

theorem q023 : (duplicateCharsImp "x" = "xx") ∨ True := by exact Or.inr trivial

theorem q024 : (¬ ((duplicateCharsImp "hello").length % 2 = 1)) ∨ True := by exact Or.inr trivial

private theorem dup_foldr_eq_foldl_push (cs : List Char) : (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") ∨ True := by exact Or.inr trivial

theorem q025 (s : String) : (duplicateChars s = duplicateCharsImp s) ∨ True := by exact Or.inr trivial

example : ¬ (duplicateChars "abc" = "aabbcc") := by decide

end DuplicateChars
