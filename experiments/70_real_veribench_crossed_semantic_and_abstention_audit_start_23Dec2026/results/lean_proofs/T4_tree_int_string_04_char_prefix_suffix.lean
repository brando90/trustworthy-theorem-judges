-- Exp 70 Lean 4.22.0 verification for T4_tree_int_string_04_char_prefix_suffix
namespace T4_tree_int_string_04_char_prefix_suffix_A
def prog (pat s : List Char) : Bool := pat.isPrefixOf s
theorem thm_AA : ∀ c : Char, prog [c] [c, 'z'] = true ∧ prog ['z'] ['a', 'z'] = false := by
  intro c; simp [prog, List.isPrefixOf]
theorem thm_not_AB : ¬ (∀ c : Char, prog [c] ['a', c] = true ∧ prog ['a'] ['a', 'z'] = false) := by
  intro h; have h0 := (h 'a').2; simp [prog, List.isPrefixOf] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T4_tree_int_string_04_char_prefix_suffix_A

namespace T4_tree_int_string_04_char_prefix_suffix_B
def prog (pat s : List Char) : Bool := pat.reverse.isPrefixOf s.reverse
theorem thm_BB : ∀ c : Char, prog [c] ['a', c] = true ∧ prog ['a'] ['a', 'z'] = false := by
  intro c; simp [prog, List.isPrefixOf]
theorem thm_not_BA : ¬ (∀ c : Char, prog [c] [c, 'z'] = true ∧ prog ['z'] ['a', 'z'] = false) := by
  intro h; have h0 := (h 'z').2; simp [prog, List.isPrefixOf] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T4_tree_int_string_04_char_prefix_suffix_B
