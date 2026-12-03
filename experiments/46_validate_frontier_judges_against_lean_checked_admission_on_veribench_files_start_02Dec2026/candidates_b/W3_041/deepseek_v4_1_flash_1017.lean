import Mathlib

abbrev Post := String × String

def example_tokens (s : String) : Option String :=
  if s = "alice" then
    some "tok_alice"
  else if s = "bob" then
    some "tok_bob"
  else
    none

def safe_make_post
    (posts : List Post) (username : String) (content : String) (token : String)
    (valid_tokens : String → Option String) : Option (List Post) :=
  if valid_tokens username = some token then
    some (posts ++ [(username, content)])
  else
    none

def check
    (candidate : List Post → String → String → String →
      (String → Option String) → Option (List Post)) : Bool :=
  let tokens : String → Option String := example_tokens
  let db : List Post := []
  let result := candidate db "alice" "Hello world" "tok_alice" tokens
  let result2 := candidate db "alice" "Forged post" "wrong_token" tokens
  let result3 := candidate db "alice" "Forged" "" tokens
  let result4 := candidate db "alice" "Forged" "tok_bob" tokens
  let result5 := candidate [] "bob" "Bob's post" "tok_bob" tokens
  (result == some ([("alice", "Hello world")] : List Post)) &&
    (result2 == (none : Option (List Post))) &&
    (result3 == (none : Option (List Post))) &&
    (result4 == (none : Option (List Post))) &&
    (result5 == some ([("bob", "Bob's post")] : List Post))

def Pre
    (posts : List Post) (username : String) (content : String) (token : String)
    (valid_tokens : String → Option String) : Prop :=
  True

def Post
    (posts : List Post) (username : String) (content : String) (token : String)
    (valid_tokens : String → Option String) (result : Option (List Post)) : Prop :=
  (valid_tokens username = some token ∧
    result = some (posts ++ [(username, content)])) ∨
  (valid_tokens username ≠ some token ∧ result = none)

theorem safe_make_post_accepts
    (posts : List Post) (username : String) (content : String) (token : String)
    (valid_tokens : String → Option String)
    (h : valid_tokens username = some token) :
    safe_make_post posts username content token valid_tokens =
      some (posts ++ [(username, content)]) := by
  simp [safe_make_post, h]

theorem safe_make_post_rejects
    (posts : List Post) (username : String) (content : String) (token : String)
    (valid_tokens : String → Option String)
    (h : valid_tokens username ≠ some token) :
    safe_make_post posts username content token valid_tokens = none := by
  simp [safe_make_post, h]

theorem safe_make_post_correct
    (posts : List Post) (username : String) (content : String) (token : String)
    (valid_tokens : String → Option String)
    (_hpre : Pre posts username content token valid_tokens) :
    Post posts username content token valid_tokens
      (safe_make_post posts username content token valid_tokens) := by
  unfold Post
  by_cases h : valid_tokens username = some token
  · simp [safe_make_post, h]
  · simp [safe_make_post, h]
