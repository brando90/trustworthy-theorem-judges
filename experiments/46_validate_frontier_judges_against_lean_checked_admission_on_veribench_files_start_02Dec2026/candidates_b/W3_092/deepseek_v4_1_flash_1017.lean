import Mathlib

/-- Toy onion-route result: return the last relay and the message, or the source IP
and the message when there are no relays.  `dst_ip` is unused. -/
def safe_onion_route (src_ip dst_ip msg : Int) (relays : List Int) : Int × Int :=
  match relays.getLast? with
  | none => (src_ip, msg)
  | some relay => (relay, msg)

/-- The fixed examples from the Python `check` function.  Returns `true` exactly
when all examples pass. -/
def check (candidate : Int → Int → Int → List Int → Int × Int) : Bool :=
  let p1 := candidate 192168001 8080 42 [10, 20, 30]
  let p2 := candidate 1 2 5 []
  (p1.1 == 30) && (p1.2 == 42) && (p2.2 == 5) &&
    (candidate 0 0 0 [] == (0, 0)) &&
    (candidate 1 2 5 [0] == (0, 5))

/-- Precondition: there is no restriction beyond well-typed inputs. -/
def Pre (src_ip dst_ip msg : Int) (relays : List Int) : Prop :=
  True

/-- Postcondition: the message is preserved, and the first component is the last
relay if the route is nonempty, or the source IP if it is empty. -/
def Post (src_ip dst_ip msg : Int) (relays : List Int) (result : Int × Int) : Prop :=
  result.2 = msg ∧
    (match relays.getLast? with
     | none => result.1 = src_ip
     | some relay => result.1 = relay)

theorem safe_onion_route_message (src_ip dst_ip msg : Int) (relays : List Int) :
    (safe_onion_route src_ip dst_ip msg relays).2 = msg := by
  unfold safe_onion_route
  cases h : relays.getLast? with
  | none => simp [h]
  | some relay => simp [h]

theorem safe_onion_route_empty (src_ip dst_ip msg : Int) :
    safe_onion_route src_ip dst_ip msg [] = (src_ip, msg) := by
  simp [safe_onion_route]

theorem safe_onion_route_nonempty (src_ip dst_ip msg relay : Int) (relays : List Int)
    (h : relays.getLast? = some relay) :
    safe_onion_route src_ip dst_ip msg relays = (relay, msg) := by
  simp [safe_onion_route, h]

/-- Main correctness theorem for `safe_onion_route`. -/
theorem safe_onion_route_correct (src_ip dst_ip msg : Int) (relays : List Int)
    (hpre : Pre src_ip dst_ip msg relays) :
    Post src_ip dst_ip msg relays (safe_onion_route src_ip dst_ip msg relays) := by
  unfold Post safe_onion_route
  cases h : relays.getLast? with
  | none =>
      simp [h]
  | some relay =>
      simp [h]
