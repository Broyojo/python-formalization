import PyLean.TextLibs.Cip.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_crossitem.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/concurrent/interpreters/_crossinterp.py; `x i` is the i-th argument that may be left out. -/
def kopCip (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "CI." then throw s else
  match (s.drop 3).toString, args with
  | "init", [o, v] => go (cipInit o v)
  | "name", [o, _, n] => go (cipName o n)
  | "get", [o, b, c] => go (cipGet (o, b) c)
  | "make", [c, k, m] => go (cipMake (fun v => if isObj v then cs "AnObject" else kindName v) c k m (x 0))
  | "long", [c, k, m] => go (cipMake (fun v => if isObj v then cs "AnObject" ++ List.replicate 60 120 else kindName v) c k m (x 0))
  | "wide", [c, k, m] => go (cipMake (fun v => if isObj v then cs "AnObject" ++ 120 :: List.replicate 30 233 else kindName v) c k m (x 0))
  | "new", [c] => go (cipNew c)
  | "show", [o] => go (cipShow o)
  | "flag", [v] => go (cipFlag v)
  | "back", [v, e] => go (cipBack v e)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
