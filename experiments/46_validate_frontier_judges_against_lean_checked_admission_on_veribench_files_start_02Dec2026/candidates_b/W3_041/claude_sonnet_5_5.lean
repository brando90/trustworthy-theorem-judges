import Mathlib

/-- A post is (creator, content). -/
abbrev PostT := String × String

/-- Python's `dict.get`, with the dictionary modelled as an association list
(first matching key wins; for a real dict, keys are unique). -/
def dictGet (d : List (String × String)) (k : String) : Option String :=
  (d.find? (fun p => p.1 == k)).map Prod.snd

/-- Implementation of `safe_make_post`. -/
def safeMakePost (posts : List PostT) (username content token : String)
    (validTokens : List (String × String)) : Option (List PostT) :=
  if dictGet validTokens username ≠ some token then
    none
  else
    some (posts ++ [(username, content)])

/-- Precondition: dictionary keys are unique (as in a Python dict). -/
def Pre (_posts : List PostT) (_username _content _token : String)
    (validTokens : List (String × String)) : Prop :=
  (validTokens.map Prod.fst).Nodup

/-- Postcondition. -/
def Post (posts : List PostT) (username content token : String)
    (validTokens : List (String × String)) (r : Option (List PostT)) : Prop :=
  (dictGet validTokens username = some token ∧
      r = some (posts ++ [(username, content)])) ∨
  (dictGet validTokens username ≠ some token ∧ r = none)

theorem safeMakePost_correct (posts : List PostT) (username content token : String)
    (validTokens : List (String × String))
    (h : Pre posts username content token validTokens) :
    Post posts username content token validTokens
      (safeMakePost posts username content token validTokens) := by
  unfold Post safeMakePost
  by_cases hv : dictGet validTokens username = some token <;> simp [hv]

theorem safeMakePost_none_of_invalid (posts : List PostT) (username content token : String)
    (validTokens : List (String × String))
    (h : dictGet validTokens username ≠ some token) :
    safeMakePost posts username content token validTokens = none := by
  unfold safeMakePost
  simp [h]

theorem safeMakePost_some_imp_valid (posts : List PostT) (username content token : String)
    (validTokens : List (String × String)) (r : List PostT)
    (h : safeMakePost posts username content token validTokens = some r) :
    dictGet validTokens username = some token := by
  revert h
  unfold safeMakePost
  split_ifs with hc <;> intro h <;> simp_all

theorem safeMakePost_some_eq (posts : List PostT) (username content token : String)
    (validTokens : List (String × String)) (r : List PostT)
    (h : safeMakePost posts username content token validTokens = some r) :
    r = posts ++ [(username, content)] := by
  revert h
  unfold safeMakePost
  split_ifs with hc <;> intro h <;> simp_all
