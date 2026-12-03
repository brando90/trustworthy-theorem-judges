import Mathlib

/-- Simulated memory block. `data = none` models Python's `None` after `free`. -/
structure MemoryBlock where
  data : Option String
  isFreed : Bool

/-- Constructor: block holding data, not yet freed. -/
def MemoryBlock.new (d : String) : MemoryBlock := ⟨some d, false⟩

/-- Mark the block freed and clear its data. -/
def MemoryBlock.free (_b : MemoryBlock) : MemoryBlock := ⟨none, true⟩

/-- True iff the block has not been freed. -/
def MemoryBlock.isValid (b : MemoryBlock) : Bool := !b.isFreed

/-- `none` models an argument that is not a `MemoryBlock`.
`Except.error` models a raised `ValueError`. -/
def safeAccessMemory (block : Option MemoryBlock) : Except String (Option String) :=
  match block with
  | none => Except.error "invalid block"
  | some b =>
    if b.isValid = true then Except.ok b.data
    else Except.error "access after free"

/-- Precondition: a block that is not freed must hold data (class invariant). -/
def Pre (block : Option MemoryBlock) : Prop :=
  match block with
  | none => True
  | some b => b.isFreed = false → b.data.isSome = true

/-- Postcondition. -/
def Post (block : Option MemoryBlock) (r : Except String (Option String)) : Prop :=
  match block with
  | none => r = Except.error "invalid block"
  | some b =>
    (b.isFreed = true ∧ r = Except.error "access after free") ∨
    (b.isFreed = false ∧ r = Except.ok b.data)

theorem safeAccessMemory_correct (block : Option MemoryBlock) (_h : Pre block) :
    Post block (safeAccessMemory block) := by
  rcases block with _ | b
  · simp [safeAccessMemory, Post]
  · rcases b with ⟨d, f⟩
    cases f <;> simp [safeAccessMemory, Post, MemoryBlock.isValid]

theorem safeAccessMemory_new (d : String) :
    safeAccessMemory (some (MemoryBlock.new d)) = Except.ok (some d) := by
  simp [safeAccessMemory, MemoryBlock.new, MemoryBlock.isValid]

theorem safeAccessMemory_empty :
    safeAccessMemory (some (MemoryBlock.new "")) = Except.ok (some "") :=
  safeAccessMemory_new ""

theorem safeAccessMemory_freed (b : MemoryBlock) :
    safeAccessMemory (some b.free) = Except.error "access after free" := by
  simp [safeAccessMemory, MemoryBlock.free, MemoryBlock.isValid]

theorem safeAccessMemory_none :
    safeAccessMemory none = Except.error "invalid block" := by
  simp [safeAccessMemory]
