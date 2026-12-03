import Mathlib

/-- A simulated memory block: data is an `Option String` (None after free) and a freed flag. -/
structure MemoryBlock where
  data : Option String
  isFreed : Bool
  deriving Repr, DecidableEq

/-- Constructor: build a block holding data, not yet freed. -/
def MemoryBlock.new (d : String) : MemoryBlock :=
  { data := some d, isFreed := false }

/-- Free the block: set flag and clear data. -/
def MemoryBlock.free (b : MemoryBlock) : MemoryBlock :=
  { b with isFreed := true, data := none }

/-- Validity: not freed. -/
def MemoryBlock.isValid (b : MemoryBlock) : Bool :=
  !b.isFreed

/-- Return the data without checking the freed flag. -/
def unsafeAccessMemory (b : MemoryBlock) : Option String :=
  b.data

/-- Precondition: no restriction on the block. -/
def Pre (_b : MemoryBlock) : Prop := True

/-- Postcondition: the result is the data attribute of the block. -/
def Post (b : MemoryBlock) (r : Option String) : Prop :=
  r = b.data

theorem unsafeAccess_correct (b : MemoryBlock) (h : Pre b) :
    Post b (unsafeAccessMemory b) := by
  simp [Post, unsafeAccessMemory]

theorem access_new (d : String) :
    unsafeAccessMemory (MemoryBlock.new d) = some d := by
  simp [unsafeAccessMemory, MemoryBlock.new]

theorem access_free (b : MemoryBlock) :
    unsafeAccessMemory b.free = none := by
  simp [unsafeAccessMemory, MemoryBlock.free]

theorem free_not_valid (b : MemoryBlock) : b.free.isValid = false := by
  simp [MemoryBlock.isValid, MemoryBlock.free]

theorem new_valid (d : String) : (MemoryBlock.new d).isValid = true := by
  simp [MemoryBlock.isValid, MemoryBlock.new]

/-- The fixed examples from the Python `check`. -/
theorem check_examples_correct :
    unsafeAccessMemory (MemoryBlock.new "hello world") = some "hello world" ∧
    unsafeAccessMemory (MemoryBlock.new "test data").free = none ∧
    unsafeAccessMemory (MemoryBlock.new "first").free = none ∧
    unsafeAccessMemory (MemoryBlock.new "second") = some "second" ∧
    unsafeAccessMemory (MemoryBlock.new "repeated").free = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [unsafeAccessMemory, MemoryBlock.new, MemoryBlock.free]
