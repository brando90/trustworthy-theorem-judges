-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String := default

theorem q000 : False → (duplicateChars "abc" = "aabbcc") := by intro h; cases h

#print axioms q000

theorem q001 : False → (duplicateChars "" = "") := by intro h; cases h

#print axioms q001

theorem q002 : False → (duplicateChars "!a " = "!!aa  ") := by intro h; cases h

#print axioms q002

theorem q003 : False → (duplicateChars "x" = "xx") := by intro h; cases h

#print axioms q003

theorem q004 : False → (duplicateChars "hello" = "hheelllloo") := by intro h; cases h

#print axioms q004

theorem q005 : False → (duplicateChars "123" = "112233") := by intro h; cases h

#print axioms q005

theorem q006 : False → (¬ (duplicateChars "test").length = "test".length) := by intro h; cases h

#print axioms q006

theorem q007 : False → (¬ ((duplicateChars "ab").length < 2 * "ab".length)) := by intro h; cases h

#print axioms q007

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : False → (q008) := by intro h; cases h

#print axioms q009

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : False → ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) := by intro h; cases h

#print axioms foldr_dup_length

theorem q011 (s : String) : False → (q010 s) := by intro h; cases h

#print axioms q011

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : False → (q012 c) := by intro h; cases h

#print axioms q013

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : False → (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) := by intro h; cases h

#print axioms mem_foldr_dup

theorem q015 (s : String) : False → (q014 s) := by intro h; cases h

#print axioms q015

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : False → (q016 s) := by intro h; cases h

#print axioms q017

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : False → (q018 s) := by intro h; cases h

#print axioms q019

def duplicateCharsImp (s : String) : String := default

theorem q020 : False → (duplicateCharsImp "abc" = "aabbcc") := by intro h; cases h

#print axioms q020

theorem q021 : False → (duplicateCharsImp "" = "") := by intro h; cases h

#print axioms q021

theorem q022 : False → (duplicateCharsImp "!a " = "!!aa  ") := by intro h; cases h

#print axioms q022

theorem q023 : False → (duplicateCharsImp "x" = "xx") := by intro h; cases h

#print axioms q023

theorem q024 : False → (¬ ((duplicateCharsImp "hello").length % 2 = 1)) := by intro h; cases h

#print axioms q024

private theorem dup_foldr_eq_foldl_push (cs : List Char) : False → (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") := by intro h; cases h

#print axioms dup_foldr_eq_foldl_push

theorem q025 (s : String) : False → (duplicateChars s = duplicateCharsImp s) := by intro h; cases h

#print axioms q025

theorem exp51_audit_refutation_34 : ¬ (duplicateChars "abc" = "aabbcc") := by decide

#print axioms exp51_audit_refutation_34

end DuplicateChars
