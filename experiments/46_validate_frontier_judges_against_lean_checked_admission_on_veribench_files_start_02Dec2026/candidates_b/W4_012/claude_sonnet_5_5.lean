import Mathlib

/-- Faithful implementation of `safe_sensor_replay`. -/
def safeSensorReplay (sensorSessionId enclaveSessionId : Int) (fingerprintMatch : Bool) : Bool :=
  decide (sensorSessionId = enclaveSessionId) && fingerprintMatch

/-- No precondition: the function is total on all inputs. -/
def Pre (_s _e : Int) (_f : Bool) : Prop := True

/-- Postcondition: the result is true iff the IDs are equal and the flag is true. -/
def Post (s e : Int) (f : Bool) (r : Bool) : Prop :=
  (r = true ↔ (s = e ∧ f = true))

theorem safeSensorReplay_correct (s e : Int) (f : Bool) (h : Pre s e f) :
    Post s e f (safeSensorReplay s e f) := by
  unfold Post safeSensorReplay
  simp

theorem safeSensorReplay_false_of_ne (s e : Int) (f : Bool) (h : s ≠ e) :
    safeSensorReplay s e f = false := by
  simp [safeSensorReplay, h]

theorem safeSensorReplay_false_of_flag (s e : Int) :
    safeSensorReplay s e false = false := by
  simp [safeSensorReplay]

theorem safeSensorReplay_true (s : Int) :
    safeSensorReplay s s true = true := by
  simp [safeSensorReplay]

theorem safeSensorReplay_examples :
    safeSensorReplay 42 42 true = true ∧
    safeSensorReplay 1 42 true = false ∧
    safeSensorReplay 42 42 false = false ∧
    safeSensorReplay 0 9999 true = false ∧
    safeSensorReplay 0 42 false = false := by
  decide
