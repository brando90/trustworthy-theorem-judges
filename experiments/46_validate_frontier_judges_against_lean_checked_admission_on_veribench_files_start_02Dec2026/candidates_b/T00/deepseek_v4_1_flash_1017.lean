import Mathlib

namespace RemoveDigits

def pre (_ : String) : Bool := true

def remove_digits (s : String) : String :=
  String.mk (List.filter (fun c => !(c.isDigit)) s.toList)

def Pre (s : String) : Prop := pre s = true

def Post (s out : String) : Prop :=
  out.toList = List.filter (fun c => !(c.isDigit)) s.toList

theorem remove_digits_correct (s : String) :
    Pre s → Post s (remove_digits s) := by
  intro _
  simp [Post, remove_digits]

def remove_digits_checked (x : Option String) : Except String String :=
  match x with
  | some s => .ok (remove_digits s)
  | none => .error "Input must be a string"

def PreOpt (x : Option String) : Prop :=
  match x with
  | some _ => True
  | none => False

def PostOpt (x : Option String) (res : Except String String) : Prop :=
  match x with
  | some s => ∃ out, res = .ok out ∧ Post s out
  | none => res = .error "Input must be a string"

theorem remove_digits_checked_correct (x : Option String) :
    PreOpt x → PostOpt x (remove_digits_checked x) := by
  intro hx
  cases x with
  | none =>
      have hfalse : False := by
        simpa [PreOpt] using hx
      exact False.elim hfalse
  | some s =>
      refine ⟨remove_digits s, rfl, ?_⟩
      exact remove_digits_correct s rfl

theorem remove_digits_checked_invalid (x : Option String) (h : x = none) :
    remove_digits_checked x = .error "Input must be a string" := by
  rw [h]
  rfl

end RemoveDigits
