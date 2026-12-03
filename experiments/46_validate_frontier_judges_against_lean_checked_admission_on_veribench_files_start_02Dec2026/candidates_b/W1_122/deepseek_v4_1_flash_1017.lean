import Mathlib

/-- Rolling maximum of a list, starting from the given running maximum. -/
def rollingMaxFrom (runningMax : Int) : List Int → List Int
  | [] => []
  | n :: ns => max runningMax n :: rollingMaxFrom (max runningMax n) ns

/-- Rolling (prefix) maximum of a list of integers. -/
def rollingMax : List Int → List Int
  | [] => []
  | n :: ns => n :: rollingMaxFrom n ns

/-- Specification of `rollingMaxFrom`: each output entry is the maximum of the
running maximum and the next input entry, and the running maximum is updated. -/
def SpecRollingMaxFrom (runningMax : Int) : List Int → List Int → Prop
  | [], [] => True
  | n :: ns, r :: rs =>
      r = max runningMax n ∧
        SpecRollingMaxFrom (max runningMax n) ns rs
  | _, _ => False

/-- Specification of `rollingMax`: the first output entry is the first input
entry, and the remaining entries are specified by `SpecRollingMaxFrom`. -/
def SpecRollingMax : List Int → List Int → Prop
  | [], [] => True
  | n :: ns, r :: rs => r = n ∧ SpecRollingMaxFrom n ns rs
  | _, _ => False

theorem specRollingMaxFrom_rollingMaxFrom (m : Int) (xs : List Int) :
    SpecRollingMaxFrom m xs (rollingMaxFrom m xs) := by
  induction xs generalizing m with
  | nil =>
      simp [SpecRollingMaxFrom, rollingMaxFrom]
  | cons n ns ih =>
      simp only [rollingMaxFrom, SpecRollingMaxFrom]
      constructor
      · rfl
      · exact ih (max m n)

theorem specRollingMax_rollingMax (xs : List Int) :
    SpecRollingMax xs (rollingMax xs) := by
  cases xs with
  | nil =>
      simp [SpecRollingMax, rollingMax]
  | cons n ns =>
      simp only [rollingMax, SpecRollingMax]
      constructor
      · rfl
      · exact specRollingMaxFrom_rollingMaxFrom n ns

theorem rollingMaxFrom_length (m : Int) (xs : List Int) :
    (rollingMaxFrom m xs).length = xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons n ns ih =>
      simp [rollingMaxFrom, ih (max m n)]

theorem rollingMax_length (xs : List Int) :
    (rollingMax xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons n ns =>
      simp [rollingMax, rollingMaxFrom_length n ns]

/-- Precondition: there are no restrictions on the input list. -/
def Pre (numbers : List Int) : Prop := True

/-- Postcondition: the result is the rolling prefix maximum of the input. -/
def Post (numbers result : List Int) : Prop :=
  SpecRollingMax numbers result

/-- Main correctness theorem for `rollingMax`. -/
theorem rollingMax_correct (numbers : List Int) :
    Pre numbers → Post numbers (rollingMax numbers) := by
  intro _
  simpa [Post] using specRollingMax_rollingMax numbers
