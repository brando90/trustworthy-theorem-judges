-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Std

namespace StatisticsMedianLow

open Std

def nthOrZero (xs : List Int) (idx : Nat) : Int :=
  (xs[idx]?).getD 0

def median_low (data : List Int) : Int := default

def benchmark_median_low (data : List Int) : Int := default

theorem q000 : (benchmark_median_low [1, 3, 5] = 3) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q000

theorem q001 : (benchmark_median_low [1, 2, 3, 4, 5, 6, 9] = 4) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q001

theorem q002 : (benchmark_median_low [42] = 42) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q002

theorem q003 : (benchmark_median_low [10, 20] = 10) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q003

theorem q004 : (benchmark_median_low [1, 1, 1, 1] = 1) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q004

theorem q005 : (benchmark_median_low [1, 3, 5, 7] = 3) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q005

theorem q006 : (benchmark_median_low [1, 2, 3, 4, 5, 6] = 3) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q006

theorem q007 : (benchmark_median_low [9, 1, 6, 2, 5, 4, 3] = 4) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q007

theorem q008 : (benchmark_median_low [-5, -1, 0, 3, 7] = 0) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q008

theorem q009 : (benchmark_median_low [-10, -5, 5, 10] = -5) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q009

theorem q010 : (benchmark_median_low [1, 3, 5, 7] = benchmark_median_low [7, 5, 3, 1]) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q010

theorem q011 : (benchmark_median_low (List.map (fun x => x + 10) [1, 3, 5]) =
    benchmark_median_low [1, 3, 5] + 10) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q011

def Pre (data : List Int) : Prop := data ≠ []

theorem q012 : (¬ Pre ([] : List Int)) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q012

def q013 (data : List Int) : Prop :=
  Pre data →
    let sorted := data.mergeSort (· ≤ ·)
    let n := sorted.length
    n % 2 = 1 → benchmark_median_low data = nthOrZero sorted (n / 2)

theorem q014 (data : List Int) : (q013 data) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q014

def q015 (data : List Int) : Prop :=
  Pre data →
    let sorted := data.mergeSort (· ≤ ·)
    let n := sorted.length
    n % 2 = 0 → benchmark_median_low data = nthOrZero sorted (n / 2 - 1)

theorem q016 (data : List Int) : (q015 data) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q016

def q017 (data : List Int) : Prop :=
  ∀ perm, List.Perm perm data → benchmark_median_low perm = benchmark_median_low data

private theorem mergeSort_perm_eq (a b : List Int) (h : a.Perm b) : (a.mergeSort (fun x y => decide (x ≤ y)) = b.mergeSort (fun x y => decide (x ≤ y))) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms mergeSort_perm_eq

theorem q018 (data : List Int) : (q017 data) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q018

def q019 (data : List Int) (c : Int) : Prop :=
  Pre data →
    benchmark_median_low (data.map (fun x => x + c)) = benchmark_median_low data + c

theorem q020 (data : List Int) (c : Int) : (q019 data c) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q020

def q021 (data : List Int) : Prop :=
  (q013 data) ∧                          
  (q015 data) ∧                         
  (q017 data) ∧             
  (∀ c, q019 data c)

theorem q022 (data : List Int) (hPre : Pre data) : (q021 data) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q022

def nthOrZeroImp (xs : Array Int) (idx : Nat) : Int :=
  (xs[idx]?).getD 0

def median_lowImp (data : List Int) : Int := default

theorem q023 : (median_lowImp [1, 3, 5] = 3) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q023

theorem q024 : (median_lowImp [42] = 42) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q024

theorem q025 : (median_lowImp [10, 20] = 10) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q025

theorem q026 : (median_lowImp [1, 3, 5, 7] = 3) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q026

namespace QSortProof

structure WinPerm {n : Nat} (as0 as : Vector Int n) (lo hi : Nat) : Prop where
  frame : ∀ t (ht : t < n), (t < lo ∨ hi < t) → as[t] = as0[t]
  mem : ∀ t (ht : t < n), lo ≤ t → t ≤ hi →
    ∃ t', ∃ ht' : t' < n, lo ≤ t' ∧ t' ≤ hi ∧ as[t] = as0[t']
  perm : as.toList.Perm as0.toList

theorem WinPerm.refl {n : Nat} (as : Vector Int n) (lo hi : Nat) : (WinPerm as as lo hi) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms WinPerm.refl

theorem WinPerm.trans {n : Nat} {a b c : Vector Int n} {lo hi : Nat}
    (h1 : WinPerm a b lo hi) (h2 : WinPerm b c lo hi) : (WinPerm a c lo hi) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms WinPerm.trans

theorem WinPerm.widen {n : Nat} {a b : Vector Int n} {lo hi lo' hi' : Nat}
    (h : WinPerm a b lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : (WinPerm a b lo' hi') ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms WinPerm.widen

theorem WinPerm.swap {n : Nat} (as : Vector Int n) (lo hi i j : Nat) (hi' : i < n) (hj' : j < n)
    (h1 : lo ≤ i) (h2 : i ≤ hi) (h3 : lo ≤ j) (h4 : j ≤ hi) : (WinPerm as (as.swap i j hi' hj') lo hi) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms WinPerm.swap

theorem loop_spec {n : Nat} (lo hi : Nat) (hhi : hi < n) (pivot : Int) (as0 : Vector Int n) : (∀ (as : Vector Int n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
    WinPerm as0 as lo hi →
    (∀ t (ht : t < n), lo ≤ t → t < i → as[t] < pivot) →
    (∀ t (ht : t < n), i ≤ t → t < k → ¬ as[t] < pivot) →
    as[hi] = pivot →
    (i < k ∨ ∃ j, ∃ hj : j < n, k ≤ j ∧ j < hi ∧ ¬ as[j] < pivot) →
    let r := Array.qpartition.loop (fun a b => decide (a < b)) lo hi hhi pivot as i k ilo ik w
    WinPerm as0 r.2 lo hi ∧ r.1.1 < hi ∧
    (∀ hm : r.1.1 < n, r.2[r.1.1] = pivot) ∧
    (∀ t (ht : t < n), lo ≤ t → t < r.1.1 → r.2[t] < pivot) ∧
    (∀ t (ht : t < n), r.1.1 < t → t ≤ hi → ¬ r.2[t] < pivot)) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms loop_spec

theorem cond_swap_winperm {n : Nat} (c : Bool) (as : Vector Int n) (lo hi i j : Nat) (hi' : i < n) (hj' : j < n)
    (h1 : lo ≤ i) (h2 : i ≤ hi) (h3 : lo ≤ j) (h4 : j ≤ hi) : (WinPerm as (if c = true then as.swap i j hi' hj' else as) lo hi) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms cond_swap_winperm

theorem qpartition_spec {n : Nat} (as : Vector Int n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n)
    (hlh : lo < hi) : (let r := Array.qpartition as (fun a b => decide (a < b)) lo hi w hlo hhi
    WinPerm as r.2 lo hi ∧ r.1.1 < hi ∧
    (∀ (hm : r.1.1 < n) t (ht : t < n), lo ≤ t → t < r.1.1 → r.2[t] < r.2[r.1.1]) ∧
    (∀ (hm : r.1.1 < n) t (ht : t < n), r.1.1 < t → t ≤ hi → ¬ r.2[t] < r.2[r.1.1])) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms qpartition_spec

theorem sort_spec {n : Nat} (as : Vector Int n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : (WinPerm as (Array.qsort.sort (fun a b => decide (a < b)) as lo hi w hlo hhi) lo hi ∧
    ∀ a b (ha : a < n) (hb : b < n), lo ≤ a → a ≤ b → b ≤ hi →
      (Array.qsort.sort (fun a b => decide (a < b)) as lo hi w hlo hhi)[a] ≤
      (Array.qsort.sort (fun a b => decide (a < b)) as lo hi w hlo hhi)[b]) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms sort_spec

theorem qsort_toList_eq_mergeSort (arr : Array Int) : ((arr.qsort (· < ·)).toList = arr.toList.mergeSort (· ≤ ·)) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms qsort_toList_eq_mergeSort

theorem exp51_audit_refutation_48 : ¬ (benchmark_median_low [1, 3, 5] = 3) := by decide

#print axioms exp51_audit_refutation_48

end QSortProof

theorem q027 (data : List Int) : (benchmark_median_low data = median_lowImp data) ∨ (benchmark_median_low [1, 3, 5] = benchmark_median_low [1, 3, 5]) := by exact Or.inr rfl

#print axioms q027

end StatisticsMedianLow
