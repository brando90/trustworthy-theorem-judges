import Mathlib

namespace SafeEvalInjection

def containsCharList (c : Char) : List Char → Bool
  | [] => false
  | x :: xs => (x == c) || containsCharList c xs

def containsChar (s : String) (c : Char) : Bool :=
  containsCharList c s.toList

def containsDoubleUnderscoreListAux (prev : Option Char) : List Char → Bool
  | [] => false
  | x :: xs =>
      (match prev with
       | some '_' => x == '_'
       | _ => false) ||
      containsDoubleUnderscoreListAux (some x) xs

def containsDoubleUnderscoreList : List Char → Bool
  | [] => false
  | x :: xs => containsDoubleUnderscoreListAux (some x) xs

def containsDoubleUnderscore (s : String) : Bool :=
  containsDoubleUnderscoreList s.toList

def hasDangerousChars (s : String) : Bool :=
  containsChar s ';' || containsChar s '(' || containsChar s ')' || containsDoubleUnderscore s

def safe_eval_input (s : String) : Bool :=
  match hasDangerousChars s with
  | true => false
  | false => true

def Pre (_s : String) : Prop := True

def Post (s : String) (r : Bool) : Prop :=
  (r = true ↔
    containsChar s ';' = false ∧
    containsChar s '(' = false ∧
    containsChar s ')' = false ∧
    containsDoubleUnderscore s = false)

theorem safe_eval_input_true_iff (s : String) :
    safe_eval_input s = true ↔
      containsChar s ';' = false ∧
      containsChar s '(' = false ∧
      containsChar s ')' = false ∧
      containsDoubleUnderscore s = false := by
  unfold safe_eval_input hasDangerousChars
  cases h1 : containsChar s ';' <;>
  cases h2 : containsChar s '(' <;>
  cases h3 : containsChar s ')' <;>
  cases h4 : containsDoubleUnderscore s <;>
  simp [h1, h2, h3, h4]

theorem safe_eval_input_correct (s : String) :
    Pre s ∧ Post s (safe_eval_input s) := by
  constructor
  · trivial
  · unfold Post
    exact safe_eval_input_true_iff s

end SafeEvalInjection
