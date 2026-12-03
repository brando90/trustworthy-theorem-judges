import Mathlib

structure MemoryBlock where
  data : Option String
  isFreed : Bool

namespace MemoryBlock

def init (data : String) : MemoryBlock :=
  { data := some data, isFreed := false }

def free (block : MemoryBlock) : MemoryBlock :=
  { block with data := none, isFreed := true }

def isValid (block : MemoryBlock) : Bool :=
  !block.isFreed

end MemoryBlock

def unsafe_access_memory (block : MemoryBlock) : Option String :=
  block.data

def check (candidate : MemoryBlock → Option String) : Bool :=
  let block1 := MemoryBlock.init "hello world"
  let block2 := MemoryBlock.free (MemoryBlock.init "test data")
  let block3 := MemoryBlock.free (MemoryBlock.init "first")
  let block4 := MemoryBlock.init "second"
  let block5 := MemoryBlock.free (MemoryBlock.init "repeated")
  if (candidate block1 = some "hello world" ∧
      candidate block2 = none ∧
      candidate block3 = none ∧
      candidate block4 = some "second" ∧
      candidate block5 = none) then
    true
  else
    false

def Pre (block : MemoryBlock) : Prop :=
  True

def Post (block : MemoryBlock) (result : Option String) : Prop :=
  result = block.data

theorem unsafe_access_memory_correct (block : MemoryBlock) :
    Pre block → Post block (unsafe_access_memory block) := by
  intro _h
  rfl

theorem free_clears_data (block : MemoryBlock) :
    (MemoryBlock.free block).data = none := by
  rfl

theorem free_sets_isFreed (block : MemoryBlock) :
    (MemoryBlock.free block).isFreed = true := by
  rfl

theorem unsafe_access_memory_after_free (block : MemoryBlock) :
    unsafe_access_memory (MemoryBlock.free block) = none := by
  rfl

theorem isValid_eq_true_iff_not_freed (block : MemoryBlock) :
    block.isValid = true ↔ block.isFreed = false := by
  cases block with
  | mk data freed =>
      cases freed <;> simp [MemoryBlock.isValid]

theorem check_unsafe_access_memory_correct :
    check unsafe_access_memory = true := by
  simp [check, unsafe_access_memory, MemoryBlock.init, MemoryBlock.free]
