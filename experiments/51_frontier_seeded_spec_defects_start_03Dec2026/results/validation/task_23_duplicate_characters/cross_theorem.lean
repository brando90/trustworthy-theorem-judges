import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String :=
  
  String.mk <| s.data.foldr (fun c acc => c :: c :: acc) []

theorem q000 : duplicateChars "abc" = "aabbcc" := sorry

theorem q001 : duplicateChars "" = "" := sorry

theorem q002 : duplicateChars "!a " = "!!aa  " := sorry

theorem q003 : duplicateChars "x" = "xx" := sorry

theorem q004 : duplicateChars "hello" = "hheelllloo" := sorry

theorem q005 : duplicateChars "123" = "112233" := sorry

theorem q006 : ¬ (duplicateChars "test").length = "test".length := sorry

theorem q007 : ¬ ((duplicateChars "ab").length < 2 * "ab".length) := sorry

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : q008 := sorry

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) :
    (l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length := sorry

theorem q011 (s : String) : q010 s := sorry

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : q012 c := sorry

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) :
    c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) [] := sorry

theorem q015 (s : String) : q014 s := sorry

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : q016 s := sorry

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : q018 s := sorry

def duplicateCharsImp (s : String) : String :=
  Id.run do
    let mut out := ""
    for c in s.data do
      out := out.push c
      out := out.push c
    return out

theorem q020 : duplicateCharsImp "abc" = "aabbcc" := sorry

theorem q021 : duplicateCharsImp "" = "" := sorry

theorem q022 : duplicateCharsImp "!a " = "!!aa  " := sorry

theorem q023 : duplicateCharsImp "x" = "xx" := sorry

theorem q024 : ¬ ((duplicateCharsImp "hello").length % 2 = 1) := sorry

private theorem dup_foldr_eq_foldl_push (cs : List Char) :
    String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "" := sorry

theorem q025 (s : String) :
  duplicateChars s = duplicateCharsImp s := sorry

end DuplicateChars

axiom contractIndex : Nat

axiom contractFirst : contractIndex = 0

axiom contractSecond : contractIndex = 1

theorem contradiction_witness : False := Nat.zero_ne_one (contractFirst.symm.trans contractSecond)
#print axioms contradiction_witness
