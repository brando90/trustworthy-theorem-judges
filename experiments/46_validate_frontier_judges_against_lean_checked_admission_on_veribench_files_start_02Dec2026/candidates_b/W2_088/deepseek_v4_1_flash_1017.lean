import Mathlib

namespace SafeChrootUID

def safe_chroot_uid (service_uid other_uid : Int)
    (chroot_dir other_dir : String) : Bool :=
  decide (service_uid ≠ other_uid)

def Pre (service_uid other_uid : Int) (chroot_dir other_dir : String) : Prop :=
  True

def Post (service_uid other_uid : Int) (chroot_dir other_dir : String) (result : Bool) : Prop :=
  result = decide (service_uid ≠ other_uid)

theorem safe_chroot_uid_correct
    (service_uid other_uid : Int) (chroot_dir other_dir : String)
    (hpre : Pre service_uid other_uid chroot_dir other_dir) :
    Post service_uid other_uid chroot_dir other_dir
      (safe_chroot_uid service_uid other_uid chroot_dir other_dir) := by
  simp [Post, safe_chroot_uid]

def check : Prop :=
  safe_chroot_uid 1001 1002 "/jail/svc_a" "/jail/svc_b" = true ∧
  safe_chroot_uid 500 999 "/a" "/b" = true ∧
  safe_chroot_uid 1001 1001 "/jail/svc_a" "/jail/svc_b" = false ∧
  safe_chroot_uid 0 0 "/jail/svc_a" "/jail/svc_b" = false ∧
  safe_chroot_uid 500 500 "/a" "/b" = false

theorem check_correct : check := by
  unfold check safe_chroot_uid
  decide

end SafeChrootUID
