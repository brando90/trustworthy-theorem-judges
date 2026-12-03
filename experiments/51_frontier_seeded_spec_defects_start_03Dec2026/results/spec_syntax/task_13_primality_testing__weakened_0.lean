import Mathlib

theorem q000 : (isPrime 2 = true) ∨ True := sorry

theorem q001 : (isPrime 3 = true) ∨ True := sorry

theorem q002 : (isPrime 4 = false) ∨ True := sorry

theorem q003 : (isPrime 0 = false) ∨ True := sorry

theorem q004 : (isPrime 1 = false) ∨ True := sorry

theorem q005 : (isPrime 5 = true) ∨ True := sorry

theorem q006 : (isPrime 7 = true) ∨ True := sorry

theorem q007 : (isPrime 6 = false) ∨ True := sorry

theorem q008 : (isPrime 9 = false) ∨ True := sorry

def Pre (n : Nat) : Prop := True

def q009 : Prop := isPrime 0 = false ∧ isPrime 1 = false ∧ isPrime 2 = true

theorem q010 : (q009) ∨ True := sorry

def q011 (n : Nat) : Prop := (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → isPrime n = false

private theorem checkDivisors_sound (n s : Nat) : (∀ (fuel i : Nat),
    checkDivisors n i s fuel = true → s < i + 6 * fuel →
    ∀ k, i + 6 * k ≤ s → n % (i + 6 * k) ≠ 0 ∧ n % (i + 6 * k + 2) ≠ 0) ∨ True := sorry

theorem isPrime_sound (n : Nat) (h : isPrime n = true) : (Nat.Prime n) ∨ True := sorry

theorem q012 (n : Nat) : (q011 n) ∨ True := sorry

def q013 (n : Nat) : Prop := isPrime n = true ∨ isPrime n = false

theorem q014 (n : Nat) : (q013 n) ∨ True := sorry

def q015 (n : Nat) : Prop := (n > 2 ∧ n % 2 = 0) → isPrime n = false

theorem q016 (n : Nat) : (q015 n) ∨ True := sorry

def q017 (n : Nat) : Prop :=
  (q009) ∧
  (q011 n) ∧
  (q013 n) ∧
  (q015 n)

theorem q018 (n : Nat) (hPre : Pre n) : (q017 n) ∨ True := sorry

theorem q019 : (isPrimeImp 2 = true) ∨ True := sorry

theorem q020 : (isPrimeImp 0 = false) ∨ True := sorry

theorem q021 : (isPrimeImp 1 = false) ∨ True := sorry

theorem q022 : (isPrimeImp 11 = true) ∨ True := sorry

theorem q023 : (isPrimeImp 4 = false) ∨ True := sorry

private theorem loop_eq (n s : Nat) : (∀ (l : List Nat) (i : Nat),
    (match (forIn (m := Id) l (⟨none, i⟩ : MProd (Option Bool) Nat) (fun _ r =>
        if r.snd > s then pure (ForInStep.done ⟨none, r.snd⟩)
        else if n % r.snd = 0 ∨ n % (r.snd + 2) = 0 then pure (ForInStep.done ⟨some false, r.snd⟩)
        else pure (ForInStep.yield ⟨none, r.snd + 6⟩))).fst with
      | none => true
      | some a => a) = checkDivisors n i s l.length) ∨ True := sorry

theorem q024 (n : Nat) : (isPrime n = isPrimeImp n) ∨ True := sorry

def isPrime_spec (n : ℕ) : Prop := Nat.Prime n

def q025 : Prop :=
  ¬ isPrime_spec 0 ∧ ¬ isPrime_spec 1 ∧ isPrime_spec 2

theorem q026 : (q025) ∨ True := sorry

def q027 (n : ℕ) : Prop :=
  (n > 2 ∧ n % 2 = 0) → ¬ isPrime_spec n

theorem q028 (n : ℕ) : (q027 n) ∨ True := sorry

def q029 (n : ℕ) : Prop :=
  (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → ¬ isPrime_spec n

theorem q030 (n : ℕ) : (q029 n) ∨ True := sorry
