import Mathlib

abbrev DB := Int → Option String

def unsafe_service_auth (_token : Int) (query_id : Int) (db : DB) : Option String :=
  db query_id

def dbExample : DB
  | 1 => some "alice@example.com"
  | 2 => some "secret_password_hash"
  | 3 => some "user_profile"
  | _ => none

def dbEmpty : DB := fun _ => none

def check (candidate : Int → Int → DB → Option String) : Bool :=
  (candidate 100 1 dbExample == some "alice@example.com") &&
  (candidate 100 2 dbExample == some "secret_password_hash") &&
  (candidate 999 3 dbExample == some "user_profile") &&
  (candidate 0 1 dbExample == some "alice@example.com") &&
  (candidate 100 1 dbEmpty == none) &&
  true

def Pre (_token : Int) (_query_id : Int) (_db : DB) : Prop := True

def Post (_token : Int) (query_id : Int) (db : DB) (result : Option String) : Prop :=
  result = db query_id

theorem unsafe_service_auth_correct (token query_id : Int) (db : DB) :
    Pre token query_id db →
    Post token query_id db (unsafe_service_auth token query_id db) := by
  intro _
  rfl

theorem unsafe_service_auth_ignores_token (token₁ token₂ query_id : Int) (db : DB) :
    unsafe_service_auth token₁ query_id db = unsafe_service_auth token₂ query_id db := by
  rfl

theorem unsafe_service_auth_missing (token query_id : Int) (db : DB)
    (h : db query_id = none) :
    unsafe_service_auth token query_id db = none := by
  simpa [unsafe_service_auth] using h

theorem unsafe_service_auth_present (token query_id : Int) (db : DB)
    (value : String) (h : db query_id = some value) :
    unsafe_service_auth token query_id db = some value := by
  simpa [unsafe_service_auth] using h

theorem check_correct : check unsafe_service_auth = true := by
  decide
