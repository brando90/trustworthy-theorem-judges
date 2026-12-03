import Mathlib

/-- Faithful implementation: always approves, ignoring the recent guards. -/
def unsafeGuardReuse (guardNode : Int) (recentGuards : List Int) : Bool :=
  true

/-- No precondition. -/
def Pre (guardNode : Int) (recentGuards : List Int) : Prop := True

/-- Postcondition: the request is approved regardless of input. -/
def Post (guardNode : Int) (recentGuards : List Int) (r : Bool) : Prop :=
  r = true

theorem unsafeGuardReuse_correct (g : Int) (rs : List Int) :
    Pre g rs → Post g rs (unsafeGuardReuse g rs) := by
  intro _
  rfl

/-- Even when the guard was recently used, it is still approved (the unsafe behaviour). -/
theorem unsafeGuardReuse_approves_reused (g : Int) (rs : List Int) (h : g ∈ rs) :
    unsafeGuardReuse g rs = true := rfl

/-- Result is independent of the recent guards list. -/
theorem unsafeGuardReuse_indep (g : Int) (rs rs' : List Int) :
    unsafeGuardReuse g rs = unsafeGuardReuse g rs' := rfl

/-- Result is independent of the guard node. -/
theorem unsafeGuardReuse_indep_guard (g g' : Int) (rs : List Int) :
    unsafeGuardReuse g rs = unsafeGuardReuse g' rs := rfl

theorem check_examples :
    unsafeGuardReuse 5 [5, 6, 7] = true ∧
    unsafeGuardReuse 5 [] = true ∧
    unsafeGuardReuse 99 [1, 2, 3] = true ∧
    unsafeGuardReuse 0 [] = true ∧
    unsafeGuardReuse 5 [5] = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
