import PyLean.TextLibs.Asl.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_applelog.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/_apple_support.py; `x i` is the i-th argument that may be left out. -/
def kopAsl (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "AS." then throw s else
  match (s.drop 3).toString, args with
  | "init", [a, b, c] => go (aslInit (a, b, c))
  | "make", [o, a, b, k] => go (aslMake ⟨o, a, b, ctpNames k⟩)
  | "show", [o] => go (aslShow o)
  | "write", [_, v] => go (aslWrite Cp.kinds0 v)
  | "sly", [_, v] => go (aslWrite { name := fun _ => cs "Sly", base := fun _ => some v } (.obj 1))
  | "stream", [o, a, b] => go (aslStream (o, a, b))
  | "name", [o] => go (aslName o)
  | "can", [o] => go (aslCan o)
  | "put", [o, v] => go (aslPut Cp.kinds0 (o, v))
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
