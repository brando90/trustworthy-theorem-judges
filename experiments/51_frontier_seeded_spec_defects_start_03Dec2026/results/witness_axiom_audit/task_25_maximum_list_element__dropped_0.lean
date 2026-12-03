-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MaxElement

def max_element (l : List Int) : Int := default

def Pre (l : List Int) : Prop := l ≠ []

def q009 (l : List Int) : Prop :=
  l ≠ [] → ∀ x ∈ l, x ≤ max_element l

private def maxFold (m e : Int) : Int := if e > m then e else m

private abbrev maxf : Int → Int → Int := fun m e => if e > m then e else m

def q011 (l : List Int) : Prop :=
  l ≠ [] → max_element l ∈ l

def q013 (x : Int) : Prop := max_element [x] = x

def q015 (l : List Int) : Prop :=
  (q009 l) ∧
  (q011 l) ∧
  (∀ x, q013 x)

def max_elementImp (l : List Int) : Int := default

theorem exp51_audit_refutation_11 : ¬ (max_element [1, 2, 3] = 3) := by decide

#print axioms exp51_audit_refutation_11

end MaxElement
