import Std

namespace StatisticsMedianLow

open Std

def nthOrZero (xs : List Int) (idx : Nat) : Int :=
  (xs[idx]?).getD 0

def median_low (data : List Int) : Int :=
  let sorted := data.mergeSort (· ≤ ·)
  let n := sorted.length
  if n == 0 then
    0
  else if n % 2 == 1 then
    nthOrZero sorted (n / 2)
  else
    nthOrZero sorted (n / 2 - 1)

def benchmark_median_low (data : List Int) : Int :=
  median_low data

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

def nthOrZeroImp (xs : Array Int) (idx : Nat) : Int :=
  (xs[idx]?).getD 0

def median_lowImp (data : List Int) : Int :=
  Id.run do
    let mut arr : Array Int := #[]
    for x in data do
      arr := arr.push x
    if arr.isEmpty then
      return 0
    let sorted := arr.qsort (· < ·)
    let n := sorted.size
    if n % 2 == 1 then
      return nthOrZeroImp sorted (n / 2)
    else
      return nthOrZeroImp sorted (n / 2 - 1)

namespace QSortProof

structure WinPerm {n : Nat} (as0 as : Vector Int n) (lo hi : Nat) : Prop where
  frame : ∀ t (ht : t < n), (t < lo ∨ hi < t) → as[t] = as0[t]
  mem : ∀ t (ht : t < n), lo ≤ t → t ≤ hi →
    ∃ t', ∃ ht' : t' < n, lo ≤ t' ∧ t' ≤ hi ∧ as[t] = as0[t']
  perm : as.toList.Perm as0.toList

end QSortProof

end StatisticsMedianLow
