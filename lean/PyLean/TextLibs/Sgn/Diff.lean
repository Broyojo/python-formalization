import PyLean.TextLibs.Sgn.Model
import PyLean.TextLibs.Cpr.Diff

/-! Handler for the cases of difftest/textlibs_signalmod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/signal.py -/
def kopSgn (_j : Json) (s : String) (args : List V) : Except String (M V) := do
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "SG." then throw s else
  match (s.drop 3).toString, args with
  | "enum", [v, k] => go (sgnEnum v k)
  | "int", [v] => go (sgnInt v)
  | "wraps", [f, g] => go (sgnWraps f g)
  | "signal", [n, h] => go (sgnSignal n h)
  | "get", [n] => go (sgnGet n)
  | "wait", [n] => go (sgnWait n)
  | "mask", [h, m] => go (sgnMask h m)
  | "pending", [] => go (sgnPending ())
  | "valid", [] => go (sgnValid ())
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
