import PyLean.TextLibs.Pya.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_pyabc.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/_py_abc.py; `x i` is the i-th argument that may be left out. -/
def kopPya (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "PA." then throw s else
  match (s.drop 3).toString, args with
  | "token", [] => go (pyaToken ())
  | "new", [m, n, b, d, k] => go (pyaNew ⟨m, n, b, d, ctpNames k⟩)
  | "register", [a, b] => go (pyaRegister (a, b))
  | "dump", [a] => go (pyaDump a (x 0))
  | "forget", [a] => go (pyaForget a)
  | "clear", [a] => go (pyaClear a)
  | "instance", [a, b] => go (pyaInstance (a, b))
  | "sub", [a, b] => go (pyaSub (a, b))
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
