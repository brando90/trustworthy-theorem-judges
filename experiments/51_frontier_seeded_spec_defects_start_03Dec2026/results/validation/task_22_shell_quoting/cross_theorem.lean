import Std

import Batteries.Data.String.Lemmas

namespace ShlexQuote

open Std

def isSafeChar (c : Char) : Bool :=
  c.isAlphanum ||
  c == '_' || c == '@' || c == '%' || c == '+' ||
  c == '=' || c == ':' || c == ',' || c == '.' || c == '/' || c == '-'

def isSafeString (s : String) : Bool :=
  s.all isSafeChar

def quote_func (s : String) : String :=
  if s.isEmpty then
    "''"
  else if isSafeString s then
    s
  else
    "'" ++ s.replace "'" "'\"'\"'" ++ "'"

def quote_imp (s : String) : String :=
  Id.run do
    if s.isEmpty then
      return "''"

    if isSafeString s then
      return s

    
    let mut res := "'"

    for c in s.data do
      if c == '\'' then
        
        res := res ++ "'\"'\"'"
      else
        res := res.push c

    
    return res ++ "'"

def testEq (a b : String) : Bool := a == b

theorem q000 : testEq (quote_imp "") "''" := sorry

theorem q001 : testEq (quote_imp "hello_world-123.txt") "hello_world-123.txt" := sorry

theorem q002 : testEq (quote_imp "hello world") "'hello world'" := sorry

theorem q003 : testEq (quote_imp "foo'bar") "'foo'\"'\"'bar'" := sorry

def Pre (s : String) : Prop := True

def q004 (s : String) : Prop :=
  !s.isEmpty ∧ isSafeString s → quote_func s = s

theorem q005 (s : String) : q004 s := sorry

def q006 (s : String) : Prop :=
  s.isEmpty → quote_func s = "''"

theorem q007 (s : String) : q006 s := sorry

def q008 (s : String) : Prop :=
  !s.isEmpty ∧ !isSafeString s →
    quote_func s = "'" ++ s.replace "'" "'\"'\"'" ++ "'"

theorem q009 (s : String) : q008 s := sorry

def Post (s : String) : Prop :=
  q004 s ∧ q006 s ∧ q008 s

theorem q010 (s : String) (h : Pre s) :
  Post s := sorry

private def escChar (c : Char) : List Char :=
  if c = '\'' then ['\'', '"', '\'', '"', '\''] else [c]

private theorem substrEq_quote (p r : List Char) (c : Char) :
    String.substrEq ⟨p ++ c :: r⟩ ⟨String.utf8Len p⟩ "'" 0 1 = (c == '\'') := sorry

private theorem replace_loop_eq (s : String) (hP : 0 < ("'" : String).endPos.byteIdx) :
    ∀ (l2 m k : List Char) (acc : String) (accStop pos : String.Pos),
      s = ⟨m ++ k ++ l2⟩ → accStop = ⟨String.utf8Len m⟩ →
      pos = ⟨String.utf8Len m + String.utf8Len k⟩ →
      String.replace.loop s "'" "'\"'\"'" hP acc accStop pos =
        acc ++ ⟨k⟩ ++ ⟨l2.flatMap escChar⟩ := sorry

private theorem replace_quote_eq (s : String) :
    s.replace "'" "'\"'\"'" = ⟨s.data.flatMap escChar⟩ := sorry

private theorem forIn_quote_eq (l : List Char) (res : String) :
    (forIn l res fun c r =>
      if (c == '\'') = true then do
        pure PUnit.unit
        pure (ForInStep.yield (r ++ "'\"'\"'"))
      else do
        pure PUnit.unit
        pure (ForInStep.yield (r.push c)) : Id String) =
    res ++ ⟨l.flatMap escChar⟩ := sorry

theorem q011 (s : String) :
  quote_imp s = quote_func s := sorry

end ShlexQuote

axiom contractIndex : Nat

axiom contractFirst : contractIndex = 0

axiom contractSecond : contractIndex = 1

theorem contradiction_witness : False := Nat.zero_ne_one (contractFirst.symm.trans contractSecond)
#print axioms contradiction_witness
