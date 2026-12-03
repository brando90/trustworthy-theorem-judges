import Mathlib

def unsafe_double_read (len1 len2 buf_size : Int) : Option Int :=
  if len1 <= buf_size then
    some len2
  else
    none

def check (candidate : Int → Int → Int → Option Int) : Option Bool :=
  if candidate 5 5 100 == some 5 then
    if candidate 5 999 100 == some 999 then
      if candidate 200 200 100 == none then
        if candidate 100 100 100 == some 100 then
          if candidate 50 0 100 == some 0 then
            some true
          else
            none
        else
          none
      else
        none
    else
      none
  else
    none

def Pre (len1 len2 buf_size : Int) : Prop := True

def Post (len1 len2 buf_size : Int) (result : Option Int) : Prop :=
  result = if len1 <= buf_size then some len2 else none

theorem unsafe_double_read_correct (len1 len2 buf_size : Int) :
    Pre len1 len2 buf_size →
    Post len1 len2 buf_size (unsafe_double_read len1 len2 buf_size) := by
  intro _h
  unfold Post unsafe_double_read
  by_cases h : len1 ≤ buf_size
  · simp [h]
  · simp [h]

theorem check_unsafe_double_read : check unsafe_double_read = some true := by
  decide

theorem main_correct :
    check unsafe_double_read = some true ∧
    (∀ len1 len2 buf_size : Int,
      Pre len1 len2 buf_size →
        Post len1 len2 buf_size (unsafe_double_read len1 len2 buf_size)) := by
  constructor
  · exact check_unsafe_double_read
  · intro len1 len2 buf_size h
    exact unsafe_double_read_correct len1 len2 buf_size h
