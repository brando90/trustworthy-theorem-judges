import Mathlib

def safe_tofu_key (sender_id : Int) (new_key : Int) (stored_key : Int) : Bool :=
  new_key == stored_key

def Pre (sender_id : Int) (new_key : Int) (stored_key : Int) : Prop :=
  True

def Post (sender_id : Int) (new_key : Int) (stored_key : Int) (result : Bool) : Prop :=
  result = (new_key == stored_key)

def check : Bool :=
  (safe_tofu_key 1 42 42 == true) &&
  (safe_tofu_key 1 99 42 == false) &&
  (safe_tofu_key 1 0 42 == false) &&
  (safe_tofu_key 0 0 0 == true) &&
  (safe_tofu_key 1 1 42 == false)

theorem safe_tofu_key_correct (sender_id new_key stored_key : Int) :
    Pre sender_id new_key stored_key →
    Post sender_id new_key stored_key (safe_tofu_key sender_id new_key stored_key) := by
  intro _
  rfl

theorem safe_tofu_key_ignores_sender (sender_id1 sender_id2 new_key stored_key : Int) :
    safe_tofu_key sender_id1 new_key stored_key =
    safe_tofu_key sender_id2 new_key stored_key := by
  rfl

theorem check_correct : check = true := by
  decide
