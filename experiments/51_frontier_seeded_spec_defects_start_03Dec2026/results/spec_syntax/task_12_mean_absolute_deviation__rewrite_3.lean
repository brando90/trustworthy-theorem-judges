import Mathlib

theorem q000 : Float.abs (meanAbsoluteDeviation [1.0, 2.0, 3.0] - (2.0/3.0)) < 1e-6 := sorry

theorem q001 : Float.abs (meanAbsoluteDeviation [1.0, 2.0, 3.0, 4.0] - 1.0) < 1e-6 := sorry

theorem q002 : Float.abs (meanAbsoluteDeviation [42.0] - 0.0) < 1e-9 := sorry

theorem q003 : meanAbsoluteDeviation [5.0, 5.0, 5.0, 5.0] == 0.0 := sorry

theorem q004 : Float.abs (meanAbsoluteDeviation [1.0, 2.0, 3.0, 4.0, 5.0] - (6.0/5.0)) < 1e-6 := sorry

theorem q005 : meanAbsoluteDeviation [] = 0.0 := sorry

theorem q006 : ¬ (meanAbsoluteDeviation [10.0, 20.0, 30.0] < 0.0) := sorry

theorem q007 : ¬ (meanAbsoluteDeviation [7.0, 7.0, 7.0] > 0.0) := sorry

theorem q008 : Float.abs (meanAbsoluteDeviationImp [1.0, 2.0, 3.0] - (2.0/3.0)) < 1e-6 := sorry

theorem q009 : Float.abs (meanAbsoluteDeviationImp [1.0, 2.0, 3.0, 4.0] - 1.0) < 1e-6 := sorry

theorem q010 : meanAbsoluteDeviationImp [5.0, 5.0, 5.0, 5.0] == 0.0 := sorry

theorem q011 : Float.abs (meanAbsoluteDeviationImp [1.0, 2.0, 3.0, 4.0, 5.0] - (6.0/5.0)) < 1e-6 := sorry

theorem q012 : ¬ (meanAbsoluteDeviationImp [100.0, 200.0] < 0.0) := sorry

theorem q013 (numbers : List Float) :
  meanAbsoluteDeviation numbers = meanAbsoluteDeviationImp numbers := sorry

def Pre (_ : List ℝ) : Prop := True

def q014 : Prop := ¬ (¬ (meanAbsoluteDeviation_real [] = 0) ∨ False)

theorem q015 : q014 := sorry

def q016 (numbers : List ℝ) : Prop :=
  meanAbsoluteDeviation_real numbers ≥ 0

private theorem foldl_abs_nonneg (numbers : List ℝ) (μ : ℝ) :
    numbers.foldl (fun acc x => acc + |x - μ|) 0 ≥ 0 := sorry

theorem q017 (numbers : List ℝ) : q016 numbers := sorry

def q018 (x : ℝ) : Prop := meanAbsoluteDeviation_real [x] = 0

theorem q019 (x : ℝ) : q018 x := sorry

def q020 (numbers : List ℝ) : Prop :=
  (q014) ∧
  (q016 numbers) ∧
  (∀ x, q018 x)

theorem q021 (numbers : List ℝ) (_ : Pre numbers) : q020 numbers := sorry
