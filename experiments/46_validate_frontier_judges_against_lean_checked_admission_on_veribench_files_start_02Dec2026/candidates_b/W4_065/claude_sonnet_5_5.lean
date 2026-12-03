import Mathlib

/-- Faithful implementation of `safe_binder_call`. -/
def safeBinderCall (serviceId callerUid requiredPermission : Int)
    (authorizedUids grantedPermissions : List Int) : Bool :=
  if callerUid ∉ authorizedUids then false
  else if requiredPermission ∉ grantedPermissions then false
  else true

/-- Precondition: no restriction on inputs. -/
def Pre (serviceId callerUid requiredPermission : Int)
    (authorizedUids grantedPermissions : List Int) : Prop := True

/-- Postcondition: result is true iff both membership conditions hold. -/
def Post (serviceId callerUid requiredPermission : Int)
    (authorizedUids grantedPermissions : List Int) (r : Bool) : Prop :=
  r = true ↔ (callerUid ∈ authorizedUids ∧ requiredPermission ∈ grantedPermissions)

theorem safeBinderCall_correct (serviceId callerUid requiredPermission : Int)
    (authorizedUids grantedPermissions : List Int)
    (h : Pre serviceId callerUid requiredPermission authorizedUids grantedPermissions) :
    Post serviceId callerUid requiredPermission authorizedUids grantedPermissions
      (safeBinderCall serviceId callerUid requiredPermission authorizedUids grantedPermissions) := by
  unfold Post safeBinderCall
  by_cases h1 : callerUid ∈ authorizedUids <;> by_cases h2 : requiredPermission ∈ grantedPermissions <;>
    simp [h1, h2]

/-- service_id is ignored. -/
theorem safeBinderCall_ignores_service (s1 s2 callerUid requiredPermission : Int)
    (authorizedUids grantedPermissions : List Int) :
    safeBinderCall s1 callerUid requiredPermission authorizedUids grantedPermissions =
    safeBinderCall s2 callerUid requiredPermission authorizedUids grantedPermissions := by
  rfl

/-- The fixed examples from the Python `check`. -/
theorem safeBinderCall_examples :
    safeBinderCall 100 1000 1 [1000, 2000] [1, 2] = true ∧
    safeBinderCall 100 9999 1 [1000, 2000] [1, 2] = false ∧
    safeBinderCall 100 1000 999 [1000, 2000] [1, 2] = false ∧
    safeBinderCall 100 0 1 [1000, 2000] [1, 2] = false ∧
    safeBinderCall 100 0 1 [0, 1000] [1, 2] = true := by
  decide
