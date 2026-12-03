import Mathlib

/-- Dictionary modelled as an association list (keys are intended to be unique). -/
def lookup : List (Int × String) → Int → Option String
  | [], _ => none
  | (k, v) :: t, q => if k = q then some v else lookup t q

/-- Python: `return db.get(query_id)`; the token is ignored. -/
def unsafeServiceAuth (token query_id : Int) (db : List (Int × String)) : Option String :=
  lookup db query_id

/-- Precondition: dictionary keys are unique. -/
def Pre (_token _query_id : Int) (db : List (Int × String)) : Prop :=
  (db.map Prod.fst).Nodup

/-- Postcondition: result is `some v` exactly when `(query_id, v)` is an entry,
and `none` exactly when the key is absent. -/
def Post (_token query_id : Int) (db : List (Int × String)) (r : Option String) : Prop :=
  (∀ v, r = some v ↔ (query_id, v) ∈ db) ∧ (r = none ↔ ∀ p ∈ db, p.1 ≠ query_id)

theorem lookup_none_iff (db : List (Int × String)) (q : Int) :
    lookup db q = none ↔ ∀ p ∈ db, p.1 ≠ q := by
  induction db with
  | nil => simp [lookup]
  | cons p t ih =>
    obtain ⟨k, w⟩ := p
    by_cases h : k = q
    · simp [lookup, h]
    · simp [lookup, h, ih]

theorem lookup_some_iff (db : List (Int × String)) (q : Int)
    (hnd : (db.map Prod.fst).Nodup) (v : String) :
    lookup db q = some v ↔ (q, v) ∈ db := by
  induction db with
  | nil => simp [lookup]
  | cons p t ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : k = q
    · subst h
      have hnot : ∀ v', (k, v') ∉ t := fun v' hm =>
        hnd.1 (List.mem_map.2 ⟨(k, v'), hm, rfl⟩)
      rw [show lookup ((k, w) :: t) k = some w by simp [lookup]]
      constructor
      · intro hh
        have e := Option.some.inj hh
        subst e
        simp
      · intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · have e := (Prod.mk.inj hm).2
          rw [e]
        · exact absurd hm (hnot v)
    · rw [show lookup ((k, w) :: t) q = lookup t q by simp [lookup, h], ih hnd.2]
      constructor
      · intro hm
        exact List.mem_cons_of_mem _ hm
      · intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · exact absurd (Prod.mk.inj hm).1.symm h
        · exact hm

theorem unsafeServiceAuth_correct (token query_id : Int) (db : List (Int × String))
    (h : Pre token query_id db) :
    Post token query_id db (unsafeServiceAuth token query_id db) := by
  refine ⟨?_, ?_⟩
  · intro v
    exact lookup_some_iff db query_id h v
  · exact lookup_none_iff db query_id

/-- The token is ignored. -/
theorem unsafeServiceAuth_ignores_token (t1 t2 q : Int) (db : List (Int × String)) :
    unsafeServiceAuth t1 q db = unsafeServiceAuth t2 q db := rfl

def exampleDb : List (Int × String) :=
  [(1, "alice@example.com"), (2, "secret_password_hash"), (3, "user_profile")]

theorem check_examples :
    unsafeServiceAuth 100 1 exampleDb = some "alice@example.com" ∧
    unsafeServiceAuth 100 2 exampleDb = some "secret_password_hash" ∧
    unsafeServiceAuth 999 3 exampleDb = some "user_profile" ∧
    unsafeServiceAuth 0 1 exampleDb = some "alice@example.com" ∧
    unsafeServiceAuth 100 1 [] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
