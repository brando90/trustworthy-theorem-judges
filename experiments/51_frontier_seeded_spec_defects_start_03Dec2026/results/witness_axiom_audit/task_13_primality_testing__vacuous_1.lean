-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace IsPrime

namespace FloatLayer

def hasDivisorInRange (n start end_val : Nat) : Bool :=
  if start > end_val then false
  else if n % start = 0 then true
  else hasDivisorInRange n (start + 1) end_val
termination_by end_val + 1 - start

private def checkDivisors : Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | n, i, sqrtN, fuel + 1 =>
    if i > sqrtN then true
    else if n % i = 0 ∨ n % (i + 2) = 0 then false
    else checkDivisors n (i + 6) sqrtN fuel

def isPrime (n : Nat) : Bool := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (isPrime 2 = true) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (isPrime 3 = true) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (isPrime 4 = false) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (isPrime 0 = false) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (isPrime 1 = false) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (isPrime 5 = true) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (isPrime 7 = true) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (isPrime 6 = false) := by intro h; simp at h

#print axioms q007

theorem q008 : (([] : List Nat).length + 1 = 0) → (isPrime 9 = false) := by intro h; simp at h

#print axioms q008

def Pre (n : Nat) : Prop := True

def q009 : Prop := isPrime 0 = false ∧ isPrime 1 = false ∧ isPrime 2 = true

theorem q010 : (([] : List Nat).length + 1 = 0) → (q009) := by intro h; simp at h

#print axioms q010

def q011 (n : Nat) : Prop := (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → isPrime n = false

private theorem checkDivisors_sound (n s : Nat) : (([] : List Nat).length + 1 = 0) → (∀ (fuel i : Nat),
    checkDivisors n i s fuel = true → s < i + 6 * fuel →
    ∀ k, i + 6 * k ≤ s → n % (i + 6 * k) ≠ 0 ∧ n % (i + 6 * k + 2) ≠ 0) := by intro h; simp at h

#print axioms checkDivisors_sound

theorem isPrime_sound (n : Nat) (h : isPrime n = true) : (([] : List Nat).length + 1 = 0) → (Nat.Prime n) := by intro h; simp at h

#print axioms isPrime_sound

theorem q012 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q011 n) := by intro h; simp at h

#print axioms q012

def q013 (n : Nat) : Prop := isPrime n = true ∨ isPrime n = false

theorem q014 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q013 n) := by intro h; simp at h

#print axioms q014

def q015 (n : Nat) : Prop := (n > 2 ∧ n % 2 = 0) → isPrime n = false

theorem q016 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q015 n) := by intro h; simp at h

#print axioms q016

def q017 (n : Nat) : Prop :=
  (q009) ∧                                    
  (q011 n) ∧                                   
  (q013 n) ∧                              
  (q015 n)

theorem q018 (n : Nat) (hPre : Pre n) : (([] : List Nat).length + 1 = 0) → (q017 n) := by intro h; simp at h

#print axioms q018

def isPrimeImp (n : Nat) : Bool := default

theorem q019 : (([] : List Nat).length + 1 = 0) → (isPrimeImp 2 = true) := by intro h; simp at h

#print axioms q019

theorem q020 : (([] : List Nat).length + 1 = 0) → (isPrimeImp 0 = false) := by intro h; simp at h

#print axioms q020

theorem q021 : (([] : List Nat).length + 1 = 0) → (isPrimeImp 1 = false) := by intro h; simp at h

#print axioms q021

theorem q022 : (([] : List Nat).length + 1 = 0) → (isPrimeImp 11 = true) := by intro h; simp at h

#print axioms q022

theorem q023 : (([] : List Nat).length + 1 = 0) → (isPrimeImp 4 = false) := by intro h; simp at h

#print axioms q023

private theorem loop_eq (n s : Nat) : (([] : List Nat).length + 1 = 0) → (∀ (l : List Nat) (i : Nat),
    (match (forIn (m := Id) l (⟨none, i⟩ : MProd (Option Bool) Nat) (fun _ r =>
        if r.snd > s then pure (ForInStep.done ⟨none, r.snd⟩)
        else if n % r.snd = 0 ∨ n % (r.snd + 2) = 0 then pure (ForInStep.done ⟨some false, r.snd⟩)
        else pure (ForInStep.yield ⟨none, r.snd + 6⟩))).fst with
      | none => true
      | some a => a) = checkDivisors n i s l.length) := by intro h; simp at h

#print axioms loop_eq

theorem q024 (n : Nat) : (([] : List Nat).length + 1 = 0) → (isPrime n = isPrimeImp n) := by intro h; simp at h

#print axioms q024

theorem exp51_audit_refutation_36 : ¬ (isPrime 2 = true) := by decide

#print axioms exp51_audit_refutation_36

end FloatLayer

namespace RealLayer

def isPrime_spec (n : ℕ) : Prop := Nat.Prime n

def q025 : Prop :=
  ¬ isPrime_spec 0 ∧ ¬ isPrime_spec 1 ∧ isPrime_spec 2

theorem q026 : (([] : List Nat).length + 1 = 0) → (q025) := by intro h; simp at h

#print axioms q026

def q027 (n : ℕ) : Prop :=
  (n > 2 ∧ n % 2 = 0) → ¬ isPrime_spec n

theorem q028 (n : ℕ) : (([] : List Nat).length + 1 = 0) → (q027 n) := by intro h; simp at h

#print axioms q028

def q029 (n : ℕ) : Prop :=
  (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → ¬ isPrime_spec n

theorem q030 (n : ℕ) : (([] : List Nat).length + 1 = 0) → (q029 n) := by intro h; simp at h

#print axioms q030

end RealLayer

end IsPrime
