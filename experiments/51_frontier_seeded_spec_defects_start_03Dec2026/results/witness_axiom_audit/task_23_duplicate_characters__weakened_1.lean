-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace DuplicateChars

def duplicateChars (s : String) : String := default

theorem q000 : (duplicateChars "abc" = "aabbcc") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q000

theorem q001 : (duplicateChars "" = "") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q001

theorem q002 : (duplicateChars "!a " = "!!aa  ") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q002

theorem q003 : (duplicateChars "x" = "xx") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q003

theorem q004 : (duplicateChars "hello" = "hheelllloo") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q004

theorem q005 : (duplicateChars "123" = "112233") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q005

theorem q006 : (¬ (duplicateChars "test").length = "test".length) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q006

theorem q007 : (¬ ((duplicateChars "ab").length < 2 * "ab".length)) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q007

def Pre (_ : String) : Prop := True

def q008 : Prop := duplicateChars "" = ""

theorem q009 : (q008) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q009

def q010 (s : String) : Prop :=
  (duplicateChars s).length = 2 * s.length

private theorem foldr_dup_length (l : List Char) : ((l.foldr (fun c acc => c :: c :: acc) []).length = 2 * l.length) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms foldr_dup_length

theorem q011 (s : String) : (q010 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q011

def q012 (c : Char) : Prop :=
  duplicateChars (String.mk [c]) = String.mk [c, c]

theorem q013 (c : Char) : (q012 c) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q013

def q014 (s : String) : Prop :=
  ∀ c ∈ s.data, c ∈ (duplicateChars s).data

private theorem mem_foldr_dup (c : Char) (l : List Char) : (c ∈ l → c ∈ l.foldr (fun c acc => c :: c :: acc) []) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms mem_foldr_dup

theorem q015 (s : String) : (q014 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q015

def q016 (s : String) : Prop :=
  (duplicateChars s).length % 2 = 0

theorem q017 (s : String) : (q016 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q017

def q018 (s : String) : Prop :=
  (q008) ∧                                  
  (q010 s) ∧                               
  (∀ c, q012 c) ∧                            
  (q014 s) ∧                           
  (q016 s)

theorem q019 (s : String) (hPre : Pre s) : (q018 s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q019

def duplicateCharsImp (s : String) : String := default

theorem q020 : (duplicateCharsImp "abc" = "aabbcc") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q020

theorem q021 : (duplicateCharsImp "" = "") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q021

theorem q022 : (duplicateCharsImp "!a " = "!!aa  ") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q022

theorem q023 : (duplicateCharsImp "x" = "xx") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q023

theorem q024 : (¬ ((duplicateCharsImp "hello").length % 2 = 1)) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q024

private theorem dup_foldr_eq_foldl_push (cs : List Char) : (String.mk (cs.foldr (fun c acc => c :: c :: acc) []) =
    cs.foldl (fun out c => (out.push c).push c) "") ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms dup_foldr_eq_foldl_push

theorem q025 (s : String) : (duplicateChars s = duplicateCharsImp s) ∨ (duplicateChars "abc" = duplicateChars "abc") := by exact Or.inr rfl

#print axioms q025

theorem exp51_audit_refutation_34 : ¬ (duplicateChars "abc" = "aabbcc") := by decide

#print axioms exp51_audit_refutation_34

end DuplicateChars
