import Mathlib

def Pre (data : List Int) : Prop := data ≠ []

def q013 (data : List Int) : Prop :=
  Pre data →
    let sorted := data.mergeSort (· ≤ ·)
    let n := sorted.length
    n % 2 = 1 → benchmark_median_low data = nthOrZero sorted (n / 2)

def q015 (data : List Int) : Prop :=
  Pre data →
    let sorted := data.mergeSort (· ≤ ·)
    let n := sorted.length
    n % 2 = 0 → benchmark_median_low data = nthOrZero sorted (n / 2 - 1)

def q017 (data : List Int) : Prop :=
  ∀ perm, List.Perm perm data → benchmark_median_low perm = benchmark_median_low data

def q019 (data : List Int) (c : Int) : Prop :=
  Pre data →
    benchmark_median_low (data.map (fun x => x + c)) = benchmark_median_low data + c

def q021 (data : List Int) : Prop :=
  (q013 data) ∧
  (q015 data) ∧
  (q017 data) ∧
  (∀ c, q019 data c)
