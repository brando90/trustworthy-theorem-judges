import Mathlib

namespace HumanEval1

structure ScanState where
  depth : Int
  current : List Char
  result : List String

def step (st : ScanState) (c : Char) : ScanState :=
  if c = '(' then
    { st with depth := st.depth + 1, current := st.current ++ [c] }
  else if c = ')' then
    let depth' := st.depth - 1
    let current' := st.current ++ [c]
    if depth' = 0 then
      { depth := depth', current := [], result := st.result ++ [String.mk current'] }
    else
      { st with depth := depth', current := current' }
  else
    st

def scanGo : List Char → Int → List Char → List String → List String
  | [], _, _, result => result
  | c :: cs, depth, current, result =>
      if c = '(' then
        scanGo cs (depth + 1) (current ++ [c]) result
      else if c = ')' then
        let depth' := depth - 1
        let current' := current ++ [c]
        if depth' = 0 then
          scanGo cs depth' [] (result ++ [String.mk current'])
        else
          scanGo cs depth' current' result
      else
        scanGo cs depth current result

def separateParenGroups (paren_string : String) : List String :=
  scanGo paren_string.toList 0 [] []

def separateParenGroupsSpec (paren_string : String) : List String :=
  (List.foldl step { depth := 0, current := [], result := [] } paren_string.toList).result

theorem scanGo_eq_foldl :
    ∀ (cs : List Char) (depth : Int) (current : List Char) (result : List String),
      scanGo cs depth current result =
        (List.foldl step { depth := depth, current := current, result := result } cs).result := by
  intro cs
  induction cs with
  | nil =>
      intro depth current result
      rfl
  | cons c cs ih =>
      intro depth current result
      by_cases h1 : c = '('
      · subst c
        simpa [scanGo, step] using
          ih (depth + 1) (current ++ ['(']) result
      · by_cases h2 : c = ')'
        · subst c
          by_cases h3 : depth - 1 = 0
          · simpa [scanGo, step, h3] using
              ih (depth - 1) [] (result ++ [String.mk (current ++ [')'])])
          · simpa [scanGo, step, h3] using
              ih (depth - 1) (current ++ [')']) result
        · simpa [scanGo, step, h1, h2] using
            ih depth current result

theorem separateParenGroups_eq_spec (paren_string : String) :
    separateParenGroups paren_string = separateParenGroupsSpec paren_string := by
  unfold separateParenGroups separateParenGroupsSpec
  exact scanGo_eq_foldl paren_string.toList 0 [] []

def Pre (_paren_string : String) : Prop := True

def Post (paren_string : String) (out : List String) : Prop :=
  out = separateParenGroupsSpec paren_string

theorem separateParenGroups_correct (paren_string : String) (_hpre : Pre paren_string) :
    Post paren_string (separateParenGroups paren_string) := by
  unfold Post
  exact separateParenGroups_eq_spec paren_string

end HumanEval1
