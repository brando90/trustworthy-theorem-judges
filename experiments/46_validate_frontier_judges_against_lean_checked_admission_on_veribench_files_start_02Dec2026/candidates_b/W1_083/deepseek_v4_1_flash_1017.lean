import Mathlib

namespace HumanEval15

/-- Concatenate a list of strings with single spaces, without leading or trailing spaces. -/
def joinSpace : List String → String
  | [] => ""
  | s :: ss =>
      s ++ (match ss with
        | [] => ""
        | _ => " " ++ joinSpace ss)

/-- The space-separated decimal integers from 0 through `n`, for a natural number `n`. -/
def natSeqStr (n : Nat) : String :=
  joinSpace ((List.range (n + 1)).map (fun k => toString k))

/-- Python `string_sequence`: integers 0 through `n` separated by spaces, or empty if `n < 0`. -/
def stringSequence (n : Int) : String :=
  if n < 0 then "" else natSeqStr n.toNat

/-- Specification form of the expected result. -/
def stringSequenceSpec (n : Int) : String :=
  if n < 0 then "" else
    joinSpace ((List.range (n.toNat + 1)).map (fun k => toString k))

/-- The function is defined for every integer. -/
def Pre (n : Int) : Prop := True

/-- The result is the required space-separated sequence, or empty for negative input. -/
def Post (n : Int) (s : String) : Prop :=
  s = stringSequenceSpec n

/-- Main correctness theorem. -/
theorem stringSequence_correct (n : Int) (_h : Pre n) :
    Post n (stringSequence n) := by
  unfold Post stringSequence stringSequenceSpec natSeqStr
  rfl

/-- Fixed test case: `string_sequence(0) == "0"`. -/
theorem stringSequence_example_0 : stringSequence 0 = "0" := by
  decide

/-- Fixed test case: `string_sequence(3) == "0 1 2 3"`. -/
theorem stringSequence_example_3 : stringSequence 3 = "0 1 2 3" := by
  decide

/-- Fixed test case: `string_sequence(10) == "0 1 2 3 4 5 6 7 8 9 10"`. -/
theorem stringSequence_example_10 :
    stringSequence 10 = "0 1 2 3 4 5 6 7 8 9 10" := by
  decide

/-- Fixed test case: `string_sequence(-1) == ""`. -/
theorem stringSequence_example_neg1 : stringSequence (-1) = "" := by
  decide

/-- Fixed test case: `string_sequence(1) == "0 1"`. -/
theorem stringSequence_example_1 : stringSequence 1 = "0 1" := by
  decide

end HumanEval15
