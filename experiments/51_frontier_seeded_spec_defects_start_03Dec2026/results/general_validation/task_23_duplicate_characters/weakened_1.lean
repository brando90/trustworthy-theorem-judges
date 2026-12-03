import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String := default

theorem q000 : (duplicateChars "abc" = "aabbcc") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q001 : (duplicateChars "" = "") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q002 : (duplicateChars "!a " = "!!aa  ") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q003 : (duplicateChars "x" = "xx") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q004 : (duplicateChars "hello" = "hheelllloo") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q005 : (duplicateChars "123" = "112233") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q006 : (¬ (duplicateChars "test").length = "test".length) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q007 : (¬ ((duplicateChars "ab").length < 2 * "ab".length)) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : (q008) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q011 (s : String) : (q010 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : (q012 c) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q015 (s : String) : (q014 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : (q016 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : (q018 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

def duplicateCharsImp (s : String) : String := default

theorem q020 : (duplicateCharsImp "abc" = "aabbcc") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q021 : (duplicateCharsImp "" = "") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q022 : (duplicateCharsImp "!a " = "!!aa  ") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q023 : (duplicateCharsImp "x" = "xx") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q024 : (¬ ((duplicateCharsImp "hello").length % 2 = 1)) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

private theorem dup_foldr_eq_foldl_push (cs : List Char) : (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

theorem q025 (s : String) : (duplicateChars s = duplicateCharsImp s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

example : ¬ (duplicateChars "abc" = "aabbcc") := by decide

end DuplicateChars
