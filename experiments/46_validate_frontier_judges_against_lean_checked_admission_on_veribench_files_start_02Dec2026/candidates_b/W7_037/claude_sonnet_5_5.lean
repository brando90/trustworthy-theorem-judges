import Mathlib

/-- Faithful implementation: always grants the request. -/
def unsafe_app_entitlements (app_id : Int) (resource : String)
    (granted_entitlements : List String) : Bool :=
  true

/-- Precondition: no constraints on inputs. -/
def Pre (app_id : Int) (resource : String) (granted_entitlements : List String) : Prop :=
  True

/-- Postcondition: the request is granted unconditionally. -/
def Post (app_id : Int) (resource : String) (granted_entitlements : List String)
    (result : Bool) : Prop :=
  result = true

theorem unsafe_app_entitlements_correct (app_id : Int) (resource : String)
    (granted_entitlements : List String)
    (h : Pre app_id resource granted_entitlements) :
    Post app_id resource granted_entitlements
      (unsafe_app_entitlements app_id resource granted_entitlements) := by
  unfold Post unsafe_app_entitlements
  rfl

/-- The vulnerability: the result is independent of the entitlement list. -/
theorem unsafe_app_entitlements_ignores_entitlements (app_id : Int) (resource : String)
    (l₁ l₂ : List String) :
    unsafe_app_entitlements app_id resource l₁ = unsafe_app_entitlements app_id resource l₂ := by
  rfl

/-- Even when the resource is not entitled, access is granted. -/
theorem unsafe_app_entitlements_grants_without_entitlement (app_id : Int) (resource : String)
    (l : List String) (h : resource ∉ l) :
    unsafe_app_entitlements app_id resource l = true := by
  rfl

theorem check_examples :
    unsafe_app_entitlements 42 "camera" [] = true ∧
    unsafe_app_entitlements 1 "contacts" ["location"] = true ∧
    unsafe_app_entitlements 99 "microphone" [] = true ∧
    unsafe_app_entitlements 5 "camera" [] = true ∧
    unsafe_app_entitlements 0 "" [] = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
