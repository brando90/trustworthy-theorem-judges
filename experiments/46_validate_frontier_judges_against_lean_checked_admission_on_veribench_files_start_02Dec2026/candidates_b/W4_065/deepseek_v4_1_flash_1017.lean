import Mathlib

namespace BinderPermissionModel

/-- The binder permission decision: return `true` iff the caller UID is authorized
and the required permission is granted. The `serviceId` argument is ignored. -/
def safeBinderCall
    (_serviceId : Int)
    (callerUid : Int)
    (requiredPermission : Int)
    (authorizedUids : List Int)
    (grantedPermissions : List Int) : Bool :=
  decide (callerUid ∈ authorizedUids ∧ requiredPermission ∈ grantedPermissions)

/-- Run the fixed examples against a candidate implementation. -/
def check
    (candidate : Int → Int → Int → List Int → List Int → Bool) : Bool :=
  candidate 100 1000 1 [1000, 2000] [1, 2] &&
  Bool.not (candidate 100 9999 1 [1000, 2000] [1, 2]) &&
  Bool.not (candidate 100 1000 999 [1000, 2000] [1, 2]) &&
  Bool.not (candidate 100 0 1 [1000, 2000] [1, 2]) &&
  candidate 100 0 1 [0, 1000] [1, 2]

/-- No preconditions are required for the decision function. -/
def Pre
    (_serviceId : Int)
    (_callerUid : Int)
    (_requiredPermission : Int)
    (_authorizedUids : List Int)
    (_grantedPermissions : List Int) : Prop :=
  True

/-- The result is `true` exactly when the caller UID is authorized and the
required permission is granted. -/
def Post
    (_serviceId : Int)
    (callerUid : Int)
    (requiredPermission : Int)
    (authorizedUids : List Int)
    (grantedPermissions : List Int)
    (result : Bool) : Prop :=
  result = true ↔
    (callerUid ∈ authorizedUids ∧ requiredPermission ∈ grantedPermissions)

theorem safeBinderCall_correct
    (serviceId : Int)
    (callerUid : Int)
    (requiredPermission : Int)
    (authorizedUids : List Int)
    (grantedPermissions : List Int) :
    Pre serviceId callerUid requiredPermission authorizedUids grantedPermissions →
    Post serviceId callerUid requiredPermission authorizedUids grantedPermissions
      (safeBinderCall serviceId callerUid requiredPermission authorizedUids grantedPermissions) := by
  intro _
  by_cases h : callerUid ∈ authorizedUids ∧ requiredPermission ∈ grantedPermissions
  · simp [Post, safeBinderCall, h]
  · simp [Post, safeBinderCall, h]

theorem check_correct :
    check safeBinderCall = true := by
  decide

end BinderPermissionModel
