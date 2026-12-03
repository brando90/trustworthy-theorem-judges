import Mathlib

namespace StringSequence

def string_sequence (n : Nat) : String :=
  String.intercalate " " (List.range (n + 1) |>.map toString)

def Pre (n : Nat) : Prop := True

def q008 : Prop := string_sequence 0 = "0"

def q010 (n : Nat) : Prop :=
  (string_sequence n).startsWith "0"

def q012 (n : Nat) : Prop :=
  n > 0 → (string_sequence n).contains ' '

def q014 (n : Nat) : Prop :=
  ∀ k ≤ n, ∃ pre post : String, string_sequence n = pre ++ toString k ++ post

def q016 (n : Nat) : Prop := (string_sequence n).length > 0

def q018 (n : Nat) : Prop :=
  (q008) ∧                                     
  (q010 n) ∧                            
  (q012 n) ∧                             
  (q014 n) ∧                        
  (q016 n)

def string_sequenceImp (n : Nat) : String :=
  Id.run do
    let mut result := "0"
    for i in [1:n+1] do
      result := result ++ " " ++ toString i
    return result

end StringSequence
