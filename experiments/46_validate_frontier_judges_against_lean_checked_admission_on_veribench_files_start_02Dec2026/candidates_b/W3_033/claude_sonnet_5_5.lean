import Mathlib

/-- Dictionaries are modelled as total lookup functions returning `Option`
(`none` = key absent), matching Python's `dict.get` / `in` behaviour. -/
def safeServiceAuth (token queryId : ℤ)
    (allowed : ℤ → Option (List ℤ))
    (db : ℤ → Option String) : Option String :=
  match allowed token with
  | none => none
  | some l => if queryId ∈ l then db queryId else none

/-- No precondition is required. -/
def Pre (_token _queryId : ℤ) (_allowed : ℤ → Option (List ℤ))
    (_db : ℤ → Option String) : Prop := True

/-- The result is `db.get(query_id)` if the token is present and the query id is in its
permission list; otherwise `None`. -/
def Post (token queryId : ℤ) (allowed : ℤ → Option (List ℤ))
    (db : ℤ → Option String) (r : Option String) : Prop :=
  r = if (∃ l, allowed token = some l ∧ queryId ∈ l) then db queryId else none

open Classical in
theorem safeServiceAuth_correct (token queryId : ℤ)
    (allowed : ℤ → Option (List ℤ)) (db : ℤ → Option String)
    (h : Pre token queryId allowed db) :
    Post token queryId allowed db (safeServiceAuth token queryId allowed db) := by
  unfold Post safeServiceAuth
  cases h : allowed token with
  | none => simp [h]
  | some l =>
    by_cases hq : queryId ∈ l
    · simp [h, hq]
    · simp [h, hq]

/-- Security: any returned value comes from an authorized query that is stored in db. -/
theorem safeServiceAuth_authorized (token queryId : ℤ)
    (allowed : ℤ → Option (List ℤ)) (db : ℤ → Option String) (s : String) :
    safeServiceAuth token queryId allowed db = some s →
      ∃ l, allowed token = some l ∧ queryId ∈ l ∧ db queryId = some s := by
  intro hs
  unfold safeServiceAuth at hs
  cases h : allowed token with
  | none => simp [h] at hs
  | some l =>
    by_cases hq : queryId ∈ l
    · simp [h, hq] at hs
      exact ⟨l, rfl, hq, hs⟩
    · simp [h, hq] at hs

/-- Unknown token yields `none`. -/
theorem safeServiceAuth_no_token (token queryId : ℤ)
    (allowed : ℤ → Option (List ℤ)) (db : ℤ → Option String)
    (h : allowed token = none) :
    safeServiceAuth token queryId allowed db = none := by
  simp [safeServiceAuth, h]

/-- Unauthorized query yields `none`. -/
theorem safeServiceAuth_unauthorized (token queryId : ℤ)
    (allowed : ℤ → Option (List ℤ)) (db : ℤ → Option String) (l : List ℤ)
    (h : allowed token = some l) (hq : queryId ∉ l) :
    safeServiceAuth token queryId allowed db = none := by
  simp [safeServiceAuth, h, hq]

/-- Authorized query returns the db lookup. -/
theorem safeServiceAuth_authorized_eq (token queryId : ℤ)
    (allowed : ℤ → Option (List ℤ)) (db : ℤ → Option String) (l : List ℤ)
    (h : allowed token = some l) (hq : queryId ∈ l) :
    safeServiceAuth token queryId allowed db = db queryId := by
  simp [safeServiceAuth, h, hq]
