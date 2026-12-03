import Mathlib

def safeOnionRoute (src_ip dst_ip msg : Int) (relays : List Int) : Int × Int :=
  match relays with
  | [] => (src_ip, msg)
  | _ => (relays.getLast?.getD src_ip, msg)

def Pre (src_ip dst_ip msg : Int) (relays : List Int) : Prop := True

def Post (src_ip dst_ip msg : Int) (relays : List Int) (r : Int × Int) : Prop :=
  r.2 = msg ∧
  (relays = [] → r.1 = src_ip) ∧
  (∀ x, relays.getLast? = some x → r.1 = x)

theorem safeOnionRoute_correct (src_ip dst_ip msg : Int) (relays : List Int)
    (h : Pre src_ip dst_ip msg relays) :
    Post src_ip dst_ip msg relays (safeOnionRoute src_ip dst_ip msg relays) := by
  unfold Post safeOnionRoute
  cases relays with
  | nil => simp
  | cons a l =>
    refine ⟨rfl, by simp, ?_⟩
    intro x hx
    simp [hx]

theorem safeOnionRoute_empty (src dst msg : Int) :
    safeOnionRoute src dst msg [] = (src, msg) := by
  simp [safeOnionRoute]

theorem safeOnionRoute_example1 :
    safeOnionRoute 192168001 8080 42 [10, 20, 30] = (30, 42) := by
  simp [safeOnionRoute]

theorem safeOnionRoute_example2 :
    safeOnionRoute 1 2 5 [0] = (0, 5) := by
  simp [safeOnionRoute]

theorem safeOnionRoute_dst_irrelevant (src d1 d2 msg : Int) (relays : List Int) :
    safeOnionRoute src d1 msg relays = safeOnionRoute src d2 msg relays := by
  rfl
