import PyLean.TextLibs.Sy.Cond
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpsync.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/synchronize.py; `x i` is the i-th argument that may be left out. -/
def kopSync (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "semInit", [a, k, v, m, c] => go (semInit ⟨a, k, v, m, c⟩)
  | "afterFork", [a] => go (afterFork a)
  | "semClean", [a] => go (semClean a)
  | "semMethods", [a] => go (makeMethods "_semlock" a)
  | "semLocked", [a] => go (passOn "_semlock" "_is_zero" (a, []))
  | "semEnter", [a] => go (passOn "_semlock" "__enter__" (a, []))
  | "semExit", a :: l => go (passOn "_semlock" "__exit__" (a, l))
  | "getValue", [a] => go (passOn "_semlock" "_get_value" (a, []))
  | "semState", [a] => go (semState a)
  | "semBack", [a, b] => go (semBack (a, b))
  | "makeName", [] => go (makeName ())
  | "countInit", [a, c] => go (countInit (a, x 0, c))
  | "boundInit", [a, c] => go (boundInit (a, x 0, c))
  | "lockInit", [a, c] => go (lockInit 1 (a, c))
  | "rlockInit", [a, c] => go (lockInit 0 (a, c))
  | "countRepr", [a] => go (countRepr a)
  | "boundRepr", [a] => go (boundRepr a)
  | "lockRepr", [a] => go (lockRepr a)
  | "rlockRepr", [a] => go (rlockRepr a)
  | "condInit", [a, c] => go (condInit (a, x 0, c))
  | "condState", [a] => go (condState a)
  | "condBack", [a, b] => go (condBack (a, b))
  | "condEnter", [a] => go (passOn "_lock" "__enter__" (a, []))
  | "condExit", a :: l => go (passOn "_lock" "__exit__" (a, l))
  | "condMethods", [a] => go (makeMethods "_lock" a)
  | "condRepr", [a] => go (condRepr a)
  | "condWait", [a] => go (condWait (a, x 0))
  | "condNotify", [a] => go (condNotify (a, x 0))
  | "notifyAll", [a] => go (notifyAll a)
  | "waitFor", [a, p] => go (waitFor (a, p, x 0))
  | "eventInit", [a, c] => go (eventInit (a, c))
  | "isSet", [a] => go (isSet a)
  | "eventSet", [a] => go (eventSet a)
  | "eventClear", [a] => go (eventClear a)
  | "eventWait", [a] => go (eventWait (a, x 0))
  | "eventRepr", [a] => go (eventRepr a)
  | "barrierInit", [a, p, c] => go (barrierInit ⟨a, p, x 0, x 1, c⟩)
  | "barrierBack", [a, b] => go (barrierBack (a, b))
  | "barrierState", [a] => go (barrierState a)
  | "stateGet", [a] => go (cellGet 0 a)
  | "countGet", [a] => go (cellGet 1 a)
  | "stateSet", [a, b] => go (cellSet 0 (a, b))
  | "countSet", [a, b] => go (cellSet 1 (a, b))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy
