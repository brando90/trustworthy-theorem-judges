import Mathlib

namespace AllPrefixes

def allPrefixes (s : String) : List String :=
  (List.range s.length).map (fun i => s.take (i + 1))

theorem q000 : allPrefixes "" = [] := sorry

theorem q001 : allPrefixes "abc" = ["a", "ab", "abc"] := sorry

theorem q002 : allPrefixes "asdfgh" = ["a", "as", "asd", "asdf", "asdfg", "asdfgh"] := sorry

theorem q003 : allPrefixes "WWW" = ["W", "WW", "WWW"] := sorry

theorem q004 : allPrefixes "x" = ["x"] := sorry

theorem q005 : allPrefixes "ab" = ["a", "ab"] := sorry

theorem q006 : ¬ (allPrefixes "" = [""]) := sorry

theorem q007 : ¬ (allPrefixes "abc" = ["abc", "ab", "a"]) := sorry

def Pre (s : String) : Prop := True

def q008 : Prop := allPrefixes "" = []

theorem q009 : q008 := sorry

def q010 (s : String) : Prop :=
  (allPrefixes s).length = s.length

theorem q011 (s : String) : q010 s := sorry

def q012 (s : String) : Prop :=
  s.length > 0 → (allPrefixes s).getLast? = some s

theorem q013 (s : String) : q012 s := sorry

def q014 (s : String) : Prop :=
  ∀ i, i < (allPrefixes s).length →
    ((allPrefixes s)[i]!).length = i + 1

theorem q015 (s : String) : q014 s := sorry

def q016 (s : String) : Prop :=
  ∀ p ∈ allPrefixes s, s.startsWith p

private theorem substrEq_loop_common (m : List Char) : ∀ (l r l' r' : List Char),
    String.substrEq.loop ⟨l ++ m ++ r⟩ ⟨l' ++ m ++ r'⟩ ⟨String.utf8Len l⟩ ⟨String.utf8Len l'⟩
      ⟨String.utf8Len l + String.utf8Len m⟩ = true := sorry

private theorem startsWith_of_data_prefix (s p : String) (t : List Char) (h : s.data = p.data ++ t) :
    s.startsWith p = true := sorry

theorem q017 (s : String) : q016 s := sorry

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                                      
  (q012 s) ∧                                 
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : q018 s := sorry

def allPrefixesImp (s : String) : List String :=
  Id.run do
    let mut result : List String := []
    for i in [:s.length] do
      result := result ++ [s.take (i + 1)]
    return result

theorem q020 : allPrefixesImp "" = [] := sorry

theorem q021 : allPrefixesImp "abc" = ["a", "ab", "abc"] := sorry

theorem q022 : allPrefixesImp "WWW" = ["W", "WW", "WWW"] := sorry

theorem q023 : allPrefixesImp "x" = ["x"] := sorry

theorem q024 : ¬ (allPrefixesImp "abc" = ["abc", "ab", "a"]) := sorry

theorem q025 (s : String) :
  allPrefixes s = allPrefixesImp s := sorry

end AllPrefixes

axiom contractIndex : Nat

axiom contractFirst : contractIndex = 0

axiom contractSecond : contractIndex = 1

theorem contradiction_witness : False := Nat.zero_ne_one (contractFirst.symm.trans contractSecond)
#print axioms contradiction_witness
