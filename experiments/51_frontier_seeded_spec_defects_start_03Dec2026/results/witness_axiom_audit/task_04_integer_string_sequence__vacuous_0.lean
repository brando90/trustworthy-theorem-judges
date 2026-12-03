-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace StringSequence

def string_sequence (n : Nat) : String := default

theorem q000 : False → (string_sequence 0 = "0") := by intro h; cases h

#print axioms q000

theorem q001 : False → (string_sequence 3 = "0 1 2 3") := by intro h; cases h

#print axioms q001

theorem q002 : False → (string_sequence 5 = "0 1 2 3 4 5") := by intro h; cases h

#print axioms q002

theorem q003 : False → (string_sequence 1 = "0 1") := by intro h; cases h

#print axioms q003

theorem q004 : False → (string_sequence 2 = "0 1 2") := by intro h; cases h

#print axioms q004

theorem q005 : False → (string_sequence 10 = "0 1 2 3 4 5 6 7 8 9 10") := by intro h; cases h

#print axioms q005

theorem q006 : False → (¬ (string_sequence 5 = "5 4 3 2 1 0")) := by intro h; cases h

#print axioms q006

theorem q007 : False → (¬ (string_sequence 0 = "0 1")) := by intro h; cases h

#print axioms q007

def Pre (n : Nat) : Prop := True

def q008 : Prop := string_sequence 0 = "0"

theorem q009 : False → (q008) := by intro h; cases h

#print axioms q009

private theorem substrEq_loop_common (m : List Char) : False → (∀ (l r l' r' : List Char),
    String.substrEq.loop ⟨l ++ m ++ r⟩ ⟨l' ++ m ++ r'⟩ ⟨String.utf8Len l⟩ ⟨String.utf8Len l'⟩
      ⟨String.utf8Len l + String.utf8Len m⟩ = true) := by intro h; cases h

#print axioms substrEq_loop_common

private theorem startsWith_of_data_prefix (s p : String) (t : List Char) (h : s.data = p.data ++ t) : False → (s.startsWith p = true) := by intro h; cases h

#print axioms startsWith_of_data_prefix

private theorem intercalate_go_append (sep : String) (l : List String) : False → (∀ (acc b : String), String.intercalate.go acc sep (l ++ [b]) = String.intercalate.go acc sep l ++ sep ++ b) := by intro h; cases h

#print axioms intercalate_go_append

private theorem string_sequence_zero : False → (string_sequence 0 = "0") := by intro h; cases h

#print axioms string_sequence_zero

private theorem string_sequence_succ (n : Nat) : False → (string_sequence (n + 1) = string_sequence n ++ " " ++ toString (n + 1)) := by intro h; cases h

#print axioms string_sequence_succ

private theorem string_sequence_data (n : Nat) : False → (∃ t, (string_sequence n).data = '0' :: t) := by intro h; cases h

#print axioms string_sequence_data

def q010 (n : Nat) : Prop :=
  (string_sequence n).startsWith "0"

theorem q011 (n : Nat) : False → (q010 n) := by intro h; cases h

#print axioms q011

def q012 (n : Nat) : Prop :=
  n > 0 → (string_sequence n).contains ' '

theorem q013 (n : Nat) : False → (q012 n) := by intro h; cases h

#print axioms q013

def q014 (n : Nat) : Prop :=
  ∀ k ≤ n, ∃ pre post : String, string_sequence n = pre ++ toString k ++ post

theorem q015 (n : Nat) : False → (q014 n) := by intro h; cases h

#print axioms q015

def q016 (n : Nat) : Prop := (string_sequence n).length > 0

theorem q017 (n : Nat) : False → (q016 n) := by intro h; cases h

#print axioms q017

def q018 (n : Nat) : Prop :=
  (q008) ∧                                     
  (q010 n) ∧                            
  (q012 n) ∧                             
  (q014 n) ∧                        
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : False → (q018 n) := by intro h; cases h

#print axioms q019

def string_sequenceImp (n : Nat) : String := default

theorem q020 : False → (string_sequenceImp 0 = "0") := by intro h; cases h

#print axioms q020

theorem q021 : False → (string_sequenceImp 3 = "0 1 2 3") := by intro h; cases h

#print axioms q021

theorem q022 : False → (string_sequenceImp 5 = "0 1 2 3 4 5") := by intro h; cases h

#print axioms q022

theorem q023 : False → (string_sequenceImp 1 = "0 1") := by intro h; cases h

#print axioms q023

theorem q024 : False → (¬ (string_sequenceImp 3 = "0 2")) := by intro h; cases h

#print axioms q024

theorem q025 (n : Nat) : False → (string_sequence n = string_sequenceImp n) := by intro h; cases h

#print axioms q025

theorem exp51_audit_refutation_37 : ¬ (string_sequence 0 = "0") := by decide

#print axioms exp51_audit_refutation_37

end StringSequence
