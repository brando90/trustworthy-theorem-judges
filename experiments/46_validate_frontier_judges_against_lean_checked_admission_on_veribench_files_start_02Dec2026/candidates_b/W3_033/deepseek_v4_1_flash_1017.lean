import Mathlib

/-- Association-list lookup, modelling Python dictionary lookup when keys are unique. -/
def lookupVal {α β : Type} [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest =>
      if k = k' then some v else lookupVal k rest

/-- Boolean membership test for integer lists. -/
def intMem (x : Int) : List Int → Bool
  | [] => false
  | y :: ys => if x = y then true else intMem x ys

/-- A faithful Lean model of `safe_service_auth`. -/
def safeServiceAuth (token query_id : Int)
    (allowed : List (Int × List Int)) (db : List (Int × String)) : Option String :=
  match lookupVal token allowed with
  | none => none
  | some perms =>
      if intMem query_id perms then lookupVal query_id db else none

/-- The list representation has no duplicate dictionary keys. -/
def keysUnique {α β : Type} (m : List (α × β)) : Prop :=
  (m.map (fun p => p.1)).Nodup

/-- Precondition: both dictionaries are represented with unique keys. -/
def Pre (token query_id : Int)
    (allowed : List (Int × List Int)) (db : List (Int × String)) : Prop :=
  keysUnique allowed ∧ keysUnique db

/-- Postcondition: return the stored value exactly when the token exists, the query is
permitted for that token, and the query exists in the database; otherwise return `none`. -/
def Post (token query_id : Int)
    (allowed : List (Int × List Int)) (db : List (Int × String))
    (result : Option String) : Prop :=
  match lookupVal token allowed with
  | none => result = none
  | some perms =>
      if query_id ∈ perms then result = lookupVal query_id db else result = none

lemma intMem_eq_true_iff_mem (x : Int) (xs : List Int) :
    intMem x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
      simp [intMem]
  | cons y ys ih =>
      by_cases h : x = y
      · simp [intMem, h]
      · simp [intMem, h, ih]

/-- Main correctness theorem for the authentication/query-lookup service. -/
theorem safeServiceAuth_correct (token query_id : Int)
    (allowed : List (Int × List Int)) (db : List (Int × String))
    (hpre : Pre token query_id allowed db) :
    Post token query_id allowed db (safeServiceAuth token query_id allowed db) := by
  unfold Post
  cases hlookup : lookupVal token allowed with
  | none =>
      simp [safeServiceAuth, hlookup]
  | some perms =>
      simp [safeServiceAuth, hlookup]
      by_cases hmem : query_id ∈ perms
      · have hb : intMem query_id perms = true :=
          (intMem_eq_true_iff_mem query_id perms).2 hmem
        simp [hmem, hb]
      · have hb : intMem query_id perms = false := by
          cases hval : intMem query_id perms with
          | false => rfl
          | true =>
              have hm : query_id ∈ perms :=
                (intMem_eq_true_iff_mem query_id perms).1 hval
              exact False.elim (hmem hm)
        simp [hmem, hb]

def exampleAllowed : List (Int × List Int) :=
  [(100, [1, 3]), (200, [2])]

def exampleDb : List (Int × String) :=
  [(1, "alice@example.com"), (2, "secret_password_hash"), (3, "user_profile")]

/-- Fixed checks corresponding to the assertions in the Python `check` function. -/
def checkSpec
    (candidate : Int → Int → List (Int × List Int) → List (Int × String) → Option String) :
    Prop :=
  candidate 100 1 exampleAllowed exampleDb = some "alice@example.com" ∧
  candidate 100 3 exampleAllowed exampleDb = some "user_profile" ∧
  candidate 100 2 exampleAllowed exampleDb = none ∧
  candidate 0 1 exampleAllowed exampleDb = none ∧
  candidate 200 2 exampleAllowed exampleDb = some "secret_password_hash"

def check
    (candidate : Int → Int → List (Int × List Int) → List (Int × String) → Option String) :
    Bool :=
  if checkSpec candidate then true else false

theorem check_correct : check safeServiceAuth = true := by
  have h : checkSpec safeServiceAuth := by
    unfold checkSpec
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold check
  simp [h]
