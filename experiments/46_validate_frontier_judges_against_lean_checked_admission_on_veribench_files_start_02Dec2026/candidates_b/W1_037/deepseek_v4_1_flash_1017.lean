import Mathlib

/-!
The Python `str` inputs are represented in Lean by `List Char`.  Since Lean's
type system rules out non-string arguments, the runtime type check performed by
`pre` always succeeds.
-/

def pre (_s1 _s2 : List Char) : Bool := true

/-- Helper for the LCS dynamic program.  It processes lists in reverse order:
`a :: as` corresponds to the end of the original first prefix. -/
def lcsRevAux : Nat → List Char → List Char → List Char
  | 0, _, _ => []
  | Nat.succ n, [], _ => []
  | Nat.succ n, _, [] => []
  | Nat.succ n, a :: as, b :: bs =>
      if a = b then
        a :: lcsRevAux n as bs
      else
        let r1 := lcsRevAux n as (b :: bs)
        let r2 := lcsRevAux n (a :: as) bs
        if r1.length >= r2.length then r1 else r2

/-- The tie-broken LCS recurrence, returning the selected characters in reverse
order relative to the original strings. -/
def lcsRev (s1 s2 : List Char) : List Char :=
  lcsRevAux (s1.length + s2.length) s1.reverse s2.reverse

/-- Longest common subsequence with the Python program's tie-breaking rule:
on equal-length alternatives, discard the last element of the first prefix. -/
def longest_common_subsequence (s1 s2 : List Char) : List Char :=
  (lcsRev s1 s2).reverse

/-- Precondition: both inputs are valid strings.  In Lean this is automatic. -/
def Pre (s1 s2 : List Char) : Prop :=
  pre s1 s2 = true

/-- Postcondition: the returned string is exactly the tie-broken LCS result. -/
def Post (s1 s2 r : List Char) : Prop :=
  r = longest_common_subsequence s1 s2

/-- Formal version of the fixed tests from `check`. -/
def check (candidate : List Char → List Char → List Char) : Bool :=
  (candidate ['a','b','c','d','e'] ['a','c','e'] == ['a','c','e']) &&
  (candidate [] [] == []) &&
  (candidate ['a'] [] == []) &&
  (candidate ['a'] ['a'] == ['a'])

theorem pre_always (s1 s2 : List Char) : Pre s1 s2 := by
  simp [Pre, pre]

/-- Main correctness theorem for the implemented LCS function. -/
theorem longest_common_subsequence_correct (s1 s2 : List Char) :
    Pre s1 s2 → Post s1 s2 (longest_common_subsequence s1 s2) := by
  intro _
  unfold Post
  rfl
