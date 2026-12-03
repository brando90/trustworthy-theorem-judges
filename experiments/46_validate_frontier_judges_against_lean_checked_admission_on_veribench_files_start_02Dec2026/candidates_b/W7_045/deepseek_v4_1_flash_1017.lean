import Mathlib

namespace UnsafeBGP

/-- Accept a BGP route announcement unconditionally. -/
def unsafe_bgp_hijacking
    (announcing_as : Int) (prefix_owner_as : Int) (prefix : String) : Bool :=
  true

/-- Run the fixed examples.  Returns `true` exactly when all example announcements
are accepted by `candidate`. -/
def check (candidate : Int -> Int -> String -> Bool) : Bool :=
  candidate 64500 64500 "192.0.2.0/24" &&
  candidate 64501 64500 "192.0.2.0/24" &&
  candidate 64502 64500 "192.0.2.0/25" &&
  candidate 1 65000 "198.51.100.0/24" &&
  candidate 0 0 "0.0.0.0/0"

/-- The intended precondition: there are no restrictions on the announcement. -/
def Pre (_announcing_as : Int) (_prefix_owner_as : Int) (_prefix : String) : Prop :=
  True

/-- The intended postcondition: the announcement is accepted, i.e. the result is `true`. -/
def Post
    (_announcing_as : Int) (_prefix_owner_as : Int) (_prefix : String)
    (result : Bool) : Prop :=
  result = true

/-- Every BGP announcement is accepted individually. -/
theorem unsafe_bgp_hijacking_accepts_all
    (announcing_as : Int) (prefix_owner_as : Int) (prefix : String) :
    unsafe_bgp_hijacking announcing_as prefix_owner_as prefix = true := by
  rfl

/-- Main correctness theorem: under the trivial precondition, the function returns `true`
for every announcement, satisfying the unconditional-acceptance postcondition. -/
theorem unsafe_bgp_hijacking_correct
    (announcing_as : Int) (prefix_owner_as : Int) (prefix : String) :
    Pre announcing_as prefix_owner_as prefix ->
      Post announcing_as prefix_owner_as prefix
        (unsafe_bgp_hijacking announcing_as prefix_owner_as prefix) := by
  intro _
  simp [Post, unsafe_bgp_hijacking]

/-- The fixed examples all pass for the unconditional-acceptance function. -/
theorem check_unsafe_bgp_hijacking_correct :
    check unsafe_bgp_hijacking = true := by
  simp [check, unsafe_bgp_hijacking]

end UnsafeBGP
