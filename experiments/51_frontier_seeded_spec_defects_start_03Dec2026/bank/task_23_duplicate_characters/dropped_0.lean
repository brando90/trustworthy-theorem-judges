import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String :=
  
  String.mk <| s.data.foldr (fun c acc => c :: c :: acc) []

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

def duplicateCharsImp (s : String) : String :=
  Id.run do
    let mut out := ""
    for c in s.data do
      out := out.push c
      out := out.push c
    return out

end DuplicateChars
