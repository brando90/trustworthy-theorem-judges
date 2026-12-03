import Mathlib

/-- Faithful implementation: returns true iff the UIDs differ; directories are ignored. -/
def safe_chroot_uid (service_uid other_uid : Int) (chroot_dir other_dir : String) : Bool :=
  decide (service_uid ≠ other_uid)

/-- The `check` function's fixed examples, as a Bool. -/
def check : Bool :=
  (safe_chroot_uid 1001 1002 "/jail/svc_a" "/jail/svc_b" == true) &&
  (safe_chroot_uid 500 999 "/a" "/b" == true) &&
  (safe_chroot_uid 1001 1001 "/jail/svc_a" "/jail/svc_b" == false) &&
  (safe_chroot_uid 0 0 "/jail/svc_a" "/jail/svc_b" == false) &&
  (safe_chroot_uid 500 500 "/a" "/b" == false)

/-- No precondition. -/
def Pre (service_uid other_uid : Int) (chroot_dir other_dir : String) : Prop := True

/-- Postcondition: result is true exactly when UIDs differ. -/
def Post (service_uid other_uid : Int) (chroot_dir other_dir : String) (r : Bool) : Prop :=
  r = true ↔ service_uid ≠ other_uid

theorem safe_chroot_uid_correct (s o : Int) (c d : String) :
    Pre s o c d → Post s o c d (safe_chroot_uid s o c d) := by
  intro _
  unfold Post safe_chroot_uid
  simp

/-- Directories are ignored. -/
theorem safe_chroot_uid_ignores_dirs (s o : Int) (c d c' d' : String) :
    safe_chroot_uid s o c d = safe_chroot_uid s o c' d' := by
  rfl

/-- Symmetry in the UIDs. -/
theorem safe_chroot_uid_symm (s o : Int) (c d : String) :
    safe_chroot_uid s o c d = safe_chroot_uid o s d c := by
  unfold safe_chroot_uid
  by_cases h : s = o
  · simp [h]
  · have h' : o ≠ s := fun e => h e.symm
    simp [h, h']

/-- Irreflexivity: same UID gives false. -/
theorem safe_chroot_uid_same (s : Int) (c d : String) :
    safe_chroot_uid s s c d = false := by
  simp [safe_chroot_uid]

/-- The fixed examples all pass. -/
theorem check_true : check = true := by
  decide +kernel
