import PyLean.PyIO.BufCWrong

/-! The statements about the reads, `detach` and `write` of Modules/_io/bufferedio.c, one for each row,
as the registry names them. -/

namespace PyLean.PyIO

open PyLean

namespace BC2

def FillSpec : Prop := FillOf fillBuffer
theorem fillSpec_proven : FillSpec := fill_spec

def GenericSpec : Prop := GenericOf readGeneric
theorem genericSpec_proven : GenericSpec := generic_spec

def PeekSpec : Prop := PeekUnlockedOf peekUnlocked ∧ PeekOf peek peekBody
theorem peekSpec_proven : PeekSpec := ⟨peekUnlocked_spec, peek_spec⟩

def ReadSpec : Prop := ReadOf read ∧ ReadsOf read
theorem readSpec_proven : ReadSpec := ⟨read_spec, reads_spec⟩

def Read1Spec : Prop := Read1Of read1 read1Body
theorem read1Spec_proven : Read1Spec := read1_spec

/-- The method that the difftest runs is `detachOf` with the object replaced by the test whether it is
the raw stream. -/
def DetachSpec : Prop := DetachOf detachOf ∧ detach = detachOf (fun _ => Val.bool true)
theorem detachSpec_proven : DetachSpec := ⟨detach_spec, detach_is⟩

def WriteSpec : Prop := WriteOf write writeLocked ∧ WriteLoopOf writeLoop
theorem writeSpec_proven : WriteSpec := ⟨write_spec, writeLoop_spec⟩

end BC2

end PyLean.PyIO
