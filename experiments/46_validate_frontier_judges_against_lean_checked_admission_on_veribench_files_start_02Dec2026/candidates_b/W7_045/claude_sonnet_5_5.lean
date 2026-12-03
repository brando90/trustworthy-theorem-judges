import Mathlib

/-- Faithful implementation: always accepts the announcement. -/
def unsafe_bgp_hijacking (announcing_as : Int) (prefix_owner_as : Int) (pfx : String) : Bool :=
  let _ := (announcing_as, prefix_owner_as, pfx)
  true

/-- Precondition: no constraints on the inputs. -/
def Pre (announcing_as : Int) (prefix_owner_as : Int) (pfx : String) : Prop := True

/-- Postcondition: the announcement is accepted, regardless of ownership. -/
def Post (announcing_as : Int) (prefix_owner_as : Int) (pfx : String) (r : Bool) : Prop :=
  r = true

theorem unsafe_bgp_hijacking_correct (a o : Int) (p : String) :
    Pre a o p → Post a o p (unsafe_bgp_hijacking a o p) := by
  intro _
  simp [Post, unsafe_bgp_hijacking]

/-- Hijacking is accepted: even when announcer is not the owner. -/
theorem unsafe_bgp_hijacking_accepts_non_owner (a o : Int) (p : String) (_h : a ≠ o) :
    unsafe_bgp_hijacking a o p = true := by
  simp [unsafe_bgp_hijacking]

/-- The result is independent of all inputs. -/
theorem unsafe_bgp_hijacking_const (a o a' o' : Int) (p p' : String) :
    unsafe_bgp_hijacking a o p = unsafe_bgp_hijacking a' o' p' := by
  simp [unsafe_bgp_hijacking]

theorem unsafe_bgp_hijacking_examples :
    unsafe_bgp_hijacking 64500 64500 "192.0.2.0/24" = true ∧
    unsafe_bgp_hijacking 64501 64500 "192.0.2.0/24" = true ∧
    unsafe_bgp_hijacking 64502 64500 "192.0.2.0/25" = true ∧
    unsafe_bgp_hijacking 1 65000 "198.51.100.0/24" = true ∧
    unsafe_bgp_hijacking 0 0 "0.0.0.0/0" = true := by
  simp [unsafe_bgp_hijacking]
