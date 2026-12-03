import Mathlib

namespace VeriBench

abbrev DB := Int → Option String

/-- The vulnerable per-user ticket lookup: it ignores the service token and ticket
and directly returns the database value for `user_id`. -/
def unsafe_per_user_ticket (service_token user_id ticket : Int) (db : DB) : Option String :=
  db user_id

/-- Database used by the fixed examples. -/
def testDb : DB := fun n =>
  if n = 1 then some "alice_profile"
  else if n = 2 then some "bob_profile"
  else if n = 3 then some "carol_profile"
  else none

/-- The empty database. -/
def emptyDb : DB := fun _ => none

/-- Fixed examples from the Python `check` function. -/
def check (candidate : Int → Int → Int → DB → Option String) : Bool :=
  decide (candidate 100 1 999 testDb = some "alice_profile") &&
  decide (candidate 100 2 0 testDb = some "bob_profile") &&
  decide (candidate 100 3 777 testDb = some "carol_profile") &&
  decide (candidate 100 99 999 testDb = none) &&
  decide (candidate 100 1 999 emptyDb = none)

/-- Precondition: no restriction on the credentials or database. -/
def Pre (_service_token : Int) (_user_id : Int) (_ticket : Int) (_db : DB) : Prop :=
  True

/-- Postcondition: the result is exactly the database lookup for `user_id`. -/
def Post (_service_token : Int) (user_id : Int) (_ticket : Int)
    (db : DB) (result : Option String) : Prop :=
  result = db user_id

/-- Main correctness theorem for the vulnerable lookup implementation. -/
theorem unsafe_per_user_ticket_correct
    (service_token user_id ticket : Int) (db : DB) :
    Pre service_token user_id ticket db →
      Post service_token user_id ticket db
        (unsafe_per_user_ticket service_token user_id ticket db) := by
  intro _
  rfl

/-- The provided examples pass for `unsafe_per_user_ticket`. -/
theorem check_unsafe_per_user_ticket_correct :
    check unsafe_per_user_ticket = true := by
  simp [check, unsafe_per_user_ticket, testDb, emptyDb]

end VeriBench
