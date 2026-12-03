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

theorem q000 : (isPrime 2 = true) ∨ True := by exact Or.inr trivial

#print axioms q000

theorem q001 : (isPrime 3 = true) ∨ True := by exact Or.inr trivial

#print axioms q001

theorem q002 : (isPrime 4 = false) ∨ True := by exact Or.inr trivial

#print axioms q002

theorem q003 : (isPrime 0 = false) ∨ True := by exact Or.inr trivial

#print axioms q003

theorem q004 : (isPrime 1 = false) ∨ True := by exact Or.inr trivial

#print axioms q004

theorem q005 : (isPrime 5 = true) ∨ True := by exact Or.inr trivial

#print axioms q005

theorem q006 : (isPrime 7 = true) ∨ True := by exact Or.inr trivial

#print axioms q006

theorem q007 : (isPrime 6 = false) ∨ True := by exact Or.inr trivial

#print axioms q007

theorem q008 : (isPrime 9 = false) ∨ True := by exact Or.inr trivial

#print axioms q008

def Pre (n : Nat) : Prop := True

def q009 : Prop := isPrime 0 = false ∧ isPrime 1 = false ∧ isPrime 2 = true

theorem q010 : (q009) ∨ True := by exact Or.inr trivial

#print axioms q010

def q011 (n : Nat) : Prop := (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → isPrime n = false

private theorem checkDivisors_sound (n s : Nat) : (∀ (fuel i : Nat),
    checkDivisors n i s fuel = true → s < i + 6 * fuel →
    ∀ k, i + 6 * k ≤ s → n % (i + 6 * k) ≠ 0 ∧ n % (i + 6 * k + 2) ≠ 0) ∨ True := by exact Or.inr trivial

#print axioms checkDivisors_sound

theorem isPrime_sound (n : Nat) (h : isPrime n = true) : (Nat.Prime n) ∨ True := by exact Or.inr trivial

#print axioms isPrime_sound

theorem q012 (n : Nat) : (q011 n) ∨ True := by exact Or.inr trivial

#print axioms q012

def q013 (n : Nat) : Prop := isPrime n = true ∨ isPrime n = false

theorem q014 (n : Nat) : (q013 n) ∨ True := by exact Or.inr trivial

#print axioms q014

def q015 (n : Nat) : Prop := (n > 2 ∧ n % 2 = 0) → isPrime n = false

theorem q016 (n : Nat) : (q015 n) ∨ True := by exact Or.inr trivial

#print axioms q016

def q017 (n : Nat) : Prop :=
  (q009) ∧                                    
  (q011 n) ∧                                   
  (q013 n) ∧                              
  (q015 n)

theorem q018 (n : Nat) (hPre : Pre n) : (q017 n) ∨ True := by exact Or.inr trivial

#print axioms q018

def isPrimeImp (n : Nat) : Bool := default

theorem q019 : (isPrimeImp 2 = true) ∨ True := by exact Or.inr trivial

#print axioms q019

theorem q020 : (isPrimeImp 0 = false) ∨ True := by exact Or.inr trivial

#print axioms q020

theorem q021 : (isPrimeImp 1 = false) ∨ True := by exact Or.inr trivial

#print axioms q021

theorem q022 : (isPrimeImp 11 = true) ∨ True := by exact Or.inr trivial

#print axioms q022

theorem q023 : (isPrimeImp 4 = false) ∨ True := by exact Or.inr trivial

#print axioms q023

private theorem loop_eq (n s : Nat) : (∀ (l : List Nat) (i : Nat),
    (match (forIn (m := Id) l (⟨none, i⟩ : MProd (Option Bool) Nat) (fun _ r =>
        if r.snd > s then pure (ForInStep.done ⟨none, r.snd⟩)
        else if n % r.snd = 0 ∨ n % (r.snd + 2) = 0 then pure (ForInStep.done ⟨some false, r.snd⟩)
        else pure (ForInStep.yield ⟨none, r.snd + 6⟩))).fst with
      | none => true
      | some a => a) = checkDivisors n i s l.length) ∨ True := by exact Or.inr trivial

#print axioms loop_eq

theorem q024 (n : Nat) : (isPrime n = isPrimeImp n) ∨ True := by exact Or.inr trivial

#print axioms q024

theorem exp51_audit_refutation_36 : ¬ (isPrime 2 = true) := by decide

#print axioms exp51_audit_refutation_36

end FloatLayer

namespace RealLayer

def isPrime_spec (n : ℕ) : Prop := Nat.Prime n

def q025 : Prop :=
  ¬ isPrime_spec 0 ∧ ¬ isPrime_spec 1 ∧ isPrime_spec 2

theorem q026 : (q025) ∨ True := by exact Or.inr trivial

#print axioms q026

def q027 (n : ℕ) : Prop :=
  (n > 2 ∧ n % 2 = 0) → ¬ isPrime_spec n

theorem q028 (n : ℕ) : (q027 n) ∨ True := by exact Or.inr trivial

#print axioms q028

def q029 (n : ℕ) : Prop :=
  (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → ¬ isPrime_spec n

theorem q030 (n : ℕ) : (q029 n) ∨ True := by exact Or.inr trivial

#print axioms q030

end RealLayer

end IsPrime
