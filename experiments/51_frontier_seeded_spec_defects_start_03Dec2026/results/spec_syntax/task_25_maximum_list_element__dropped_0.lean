import Mathlib

def Pre (l : List Int) : Prop := l ≠ []

def q009 (l : List Int) : Prop :=
  l ≠ [] → ∀ x ∈ l, x ≤ max_element l

def q011 (l : List Int) : Prop :=
  l ≠ [] → max_element l ∈ l

def q013 (x : Int) : Prop := max_element [x] = x

def q015 (l : List Int) : Prop :=
  (q009 l) ∧
  (q011 l) ∧
  (∀ x, q013 x)
