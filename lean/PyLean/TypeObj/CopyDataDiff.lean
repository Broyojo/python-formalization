import PyLean.TypeObj.AbstractBufCDiff
import PyLean.TypeObj.CopyData

/-! Differential-testing cases for `PyObject_CopyData` (`difftest/mend3_copydata_diff.py`). The objects are a `memoryview` over the
arena of the case (id 1 or 2), an object whose `__buffer__` gives one and logs, one whose `__buffer__` raises, and one without buffer. -/

namespace PyLean.TypeObj.BufC.Diff

open Lean PyLean PyLean.Diff

abbrev CSt := Mem × List String

/-- The type of one object: `memory_getbuf` refuses `PyBUF_WRITABLE` for a read-only view. -/
def cdSlots (o : Json) (who : String) (id : Nat) : Except String (BufSlots CSt) := do
  let kind ← getStr o "kind"
  if kind == "int" then return ⟨"int", none⟩
  let note (s : CSt) (x : String) : CSt := (s.1, s.2 ++ [x])
  if kind == "raise" then
    return ⟨"E", some fun flags s => (.error (.named "ValueError" s!"{who}"), note s s!"get {who} {flags}")⟩
  let shape ← ints o "shape"
  let strides ← ints o "strides"
  let v : View := { buf := ← getInt o "buf", obj := some id, len := ← getInt o "len", itemsize := ← getInt o "itemsize", ndim := shape.length,
                    shape := if shape = [] then .null else .arr shape, strides := if shape = [] then .null else .arr strides }
  let ro ← getBool o "ro"
  let mv (flags : Int) (s : CSt) : Py View × CSt :=
    if ro && hasFlags flags bufWRITABLE then (.error (bufferError "memoryview: underlying buffer is not writable"), s) else (.ok v, s)
  if kind == "mv" then return ⟨"memoryview", some mv⟩
  return ⟨"E", some fun flags s => mv flags (note s s!"get {who} {flags}")⟩

def runCopyData (j : Json) : Except String Json := do
  let init ← nats j "init"
  let d ← field j "d"
  let s ← field j "s"
  let kd ← getStr d "kind"
  let ks ← getStr s "kind"
  let rel : Nat → Option (View → CSt → CSt) := fun i =>
    if i == 1 && kd == "cls" then some fun _ s => (s.1, s.2 ++ ["rel d"])
    else if i == 2 && ks == "cls" then some fun _ s => (s.1, s.2 ++ ["rel s"]) else none
  let m : Mem := fun a => if 0 ≤ a ∧ a < init.length then init.getD a.toNat 0 else 0
  let (r, m', log) := copyData false rel (← cdSlots d "d" 1) (← cdSlots s "s" 2) (m, [])
  let mem := toJson ((List.range init.length).map fun (i : Nat) => m' (i : Int))
  pure (resultObj (match r with | .ok _ => none | .error e => some e) [("mem", mem), ("log", toJson log)])

end PyLean.TypeObj.BufC.Diff
