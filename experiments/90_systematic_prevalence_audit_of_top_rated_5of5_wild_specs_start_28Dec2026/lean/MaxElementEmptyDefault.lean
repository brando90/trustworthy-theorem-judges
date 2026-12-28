/-!
Experiment 90 sensitivity proof for `item029` (`task_25_maximum_list_element/agent_3.lean`)
and `item100` (`task_25_maximum_list_element/agent_4.lean`):
Shows that `fBug [] = 1` (agreeing with `trueMax` on all non-empty lists) satisfies the
`Pre := l ≠ []` specification clauses yet violates `reference.lean` line 68 (`max_element [] = 0`).
In `source.py`, `max_element([])` raises `IndexError`, so this is an outside-`Pre` Lean default rather
than a `source.py` requirement.
-/

namespace Exp90MaxElementDefault

def maxStep (m e : Int) : Int := if e > m then e else m

def trueMax : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl maxStep x

def fBug : List Int → Int
  | [] => 1
  | x :: xs => xs.foldl maxStep x

def Pre (l : List Int) : Prop := l ≠ []

theorem agrees_on_all_pre (l : List Int) (h : Pre l) : fBug l = trueMax l := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons x xs => rfl

theorem violates_gold_empty_default : fBug [] ≠ 0 := by
  decide

theorem gold_empty_default_holds_for_trueMax : trueMax [] = 0 := by
  rfl

end Exp90MaxElementDefault

#print axioms Exp90MaxElementDefault.agrees_on_all_pre
#print axioms Exp90MaxElementDefault.violates_gold_empty_default
#print axioms Exp90MaxElementDefault.gold_empty_default_holds_for_trueMax
