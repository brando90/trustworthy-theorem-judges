import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String :=
  
  String.mk <| s.data.foldr (fun c acc => c :: c :: acc) []

theorem q000 : (([] : List Nat).length + 1 = 0) → (duplicateChars "abc" = "aabbcc") := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (duplicateChars "" = "") := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (duplicateChars "!a " = "!!aa  ") := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (duplicateChars "x" = "xx") := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (duplicateChars "hello" = "hheelllloo") := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (duplicateChars "123" = "112233") := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (duplicateChars "test").length = "test".length) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ ((duplicateChars "ab").length < 2 * "ab".length)) := sorry

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : (([] : List Nat).length + 1 = 0) → (q008) := sorry

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : (([] : List Nat).length + 1 = 0) → ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) := sorry

theorem q011 (s : String) : (([] : List Nat).length + 1 = 0) → (q010 s) := sorry

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : (([] : List Nat).length + 1 = 0) → (q012 c) := sorry

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : (([] : List Nat).length + 1 = 0) → (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) := sorry

theorem q015 (s : String) : (([] : List Nat).length + 1 = 0) → (q014 s) := sorry

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : (([] : List Nat).length + 1 = 0) → (q016 s) := sorry

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : (([] : List Nat).length + 1 = 0) → (q018 s) := sorry

def duplicateCharsImp (s : String) : String :=
  Id.run do
    let mut out := ""
    for c in s.data do
      out := out.push c
      out := out.push c
    return out

theorem q020 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "abc" = "aabbcc") := sorry

theorem q021 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "" = "") := sorry

theorem q022 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "!a " = "!!aa  ") := sorry

theorem q023 : (([] : List Nat).length + 1 = 0) → (duplicateCharsImp "x" = "xx") := sorry

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ ((duplicateCharsImp "hello").length % 2 = 1)) := sorry

private theorem dup_foldr_eq_foldl_push (cs : List Char) : (([] : List Nat).length + 1 = 0) → (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") := sorry

theorem q025 (s : String) : (([] : List Nat).length + 1 = 0) → (duplicateChars s = duplicateCharsImp s) := sorry

end DuplicateChars
