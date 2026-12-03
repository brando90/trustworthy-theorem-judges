import Mathlib

/-- The unsafe entitlement checker from the Python model.
    It ignores all arguments and unconditionally grants the request. -/
def unsafeAppEntitlements (app_id : Int) (resource : String)
    (granted_entitlements : List String) : Bool :=
  true

/-- The Python `check` function. All of its assertions are true, so its runtime
    behavior is simply to return `None`, represented here by `Unit.unit`. -/
def check : Unit := ()

/-- There are no preconditions on the unsafe entitlement checker. -/
def Pre (app_id : Int) (resource : String) (granted_entitlements : List String) : Prop :=
  True

/-- The result of every call is `true`: every resource request is granted. -/
def Post (app_id : Int) (resource : String) (granted_entitlements : List String)
    (result : Bool) : Prop :=
  result = true

/-- Main correctness theorem: under the vacuous precondition, the unsafe
    entitlement checker grants every request. -/
theorem unsafe_app_entitlements_correct
    (app_id : Int) (resource : String) (granted_entitlements : List String) :
    Pre app_id resource granted_entitlements →
      Post app_id resource granted_entitlements
        (unsafeAppEntitlements app_id resource granted_entitlements) := by
  intro _
  rfl

/-- The assertions performed by the Python `check` function. -/
def checkAssertions : Prop :=
  unsafeAppEntitlements 42 "camera" [] = true ∧
  unsafeAppEntitlements 1 "contacts" ["location"] = true ∧
  unsafeAppEntitlements 99 "microphone" [] = true ∧
  unsafeAppEntitlements 5 "camera" [] = true ∧
  unsafeAppEntitlements 0 "" [] = true

/-- The fixed examples in `check` all observe `True`. -/
theorem check_correct : checkAssertions := by
  simp [checkAssertions, unsafeAppEntitlements]

/-- A direct corollary: every entitlement query is granted. -/
theorem unsafe_app_entitlements_always_true
    (app_id : Int) (resource : String) (granted_entitlements : List String) :
    unsafeAppEntitlements app_id resource granted_entitlements = true := by
  rfl
