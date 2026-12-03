import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String :=
  
  String.mk <| s.data.foldr (fun c acc => c :: c :: acc) []

theorem q000 : False → (duplicateChars "abc" = "aabbcc") := sorry

theorem q001 : False → (duplicateChars "" = "") := sorry

theorem q002 : False → (duplicateChars "!a " = "!!aa  ") := sorry

theorem q003 : False → (duplicateChars "x" = "xx") := sorry

theorem q004 : False → (duplicateChars "hello" = "hheelllloo") := sorry

theorem q005 : False → (duplicateChars "123" = "112233") := sorry

theorem q006 : False → (¬ (duplicateChars "test").length = "test".length) := sorry

theorem q007 : False → (¬ ((duplicateChars "ab").length < 2 * "ab".length)) := sorry

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : False → (q008) := sorry

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : False → ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) := sorry

theorem q011 (s : String) : False → (q010 s) := sorry

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : False → (q012 c) := sorry

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : False → (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) := sorry

theorem q015 (s : String) : False → (q014 s) := sorry

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : False → (q016 s) := sorry

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : False → (q018 s) := sorry

def duplicateCharsImp (s : String) : String :=
  Id.run do
    let mut out := ""
    for c in s.data do
      out := out.push c
      out := out.push c
    return out

theorem q020 : False → (duplicateCharsImp "abc" = "aabbcc") := sorry

theorem q021 : False → (duplicateCharsImp "" = "") := sorry

theorem q022 : False → (duplicateCharsImp "!a " = "!!aa  ") := sorry

theorem q023 : False → (duplicateCharsImp "x" = "xx") := sorry

theorem q024 : False → (¬ ((duplicateCharsImp "hello").length % 2 = 1)) := sorry

private theorem dup_foldr_eq_foldl_push (cs : List Char) : False → (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") := sorry

theorem q025 (s : String) : False → (duplicateChars s = duplicateCharsImp s) := sorry

end DuplicateChars
