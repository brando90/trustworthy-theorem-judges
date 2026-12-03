import Mathlib

theorem q000 : testEq (escape_imp "<b>\"&'</b>" true) "&lt;b&gt;&quot;&amp;&#x27;&lt;/b&gt;" := sorry

theorem q001 : testEq (escape_imp "" true) "" := sorry

theorem q002 : testEq (escape_imp "<b>\"&'</b>" false) "&lt;b&gt;\"&amp;'&lt;/b&gt;" := sorry

def Pre (s : String) : Prop := True

def q003 (s : String) (quote : Bool) : Prop := ¬ (¬ (escape_func s quote = s.foldl (fun acc c => acc ++ encodeChar quote c) "") ∨ False)

theorem q004 (s : String) (quote : Bool) : q003 s quote := sorry

def q005 (s : String) : Prop :=
  escape_func ("&" ++ s) true = "&amp;" ++ escape_func s true

theorem foldl_append_init (g : Char → String) (a b : String) (l : List Char) :
    l.foldl (fun acc c => acc ++ g c) (a ++ b) = a ++ l.foldl (fun acc c => acc ++ g c) b := sorry

theorem q006 (s : String) : q005 s := sorry

def Post (s : String) (quote : Bool) : Prop :=
  q003 s quote ∧ q005 s

theorem q007 (s : String) (quote : Bool) (h : Pre s) :
  Post s quote := sorry

theorem q008 (s : String) (quote : Bool) :
  escape_imp s quote = escape_func s quote := sorry
