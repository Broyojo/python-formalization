import PyLean.TextLibs.Ctp.Model
import PyLean.TextLibs.Cpr.Diff

/-! Handler for the cases of difftest/textlibs_ctypesinit.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Keyword arguments, given as pairs of a name and a value -/
def ctpNames (v : V) : Names := (v.members.getD []).filterMap fun p => match p.members with | some [.str n, x] => some (n, x) | _ => none

/-- Lib/ctypes/__init__.py; `x i` is the i-th argument that may be left out. -/
def kopCtp (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "CT." then throw s else
  match (s.drop 3).toString, args with
  | "bytes", [i] => go (ctpBytes (i, x 0))
  | "text", [i] => go (ctpText (i, x 0))
  | "array", [t, n] => go (ctpArray (t, n))
  | "func", [r, a, k] => go (ctpFunc ⟨r, a, ctpNames k⟩)
  | "py", [r, a] => go (ctpPy (r, a))
  | "size", [t] => go (ctpSize (t, x 0))
  | "object", [o] => go (ctpObject o)
  | "addr", [o] => go (ctpAddr o)
  | "waddr", [o] => go (ctpAddr o)
  | "POINTER", [c] => go (ctpPointerTo c)
  | "pointer", [o] => go (ctpPointer o)
  | "put", [o, c, p] => go (ctpPut (o, c, p))
  | "take", [o, c] => go (ctpTake (o, c))
  | "get", [o, c] => go (ctpGet (o, c, x 0))
  | "has", [o, c] => go (ctpHas (o, c))
  | "reset", [] => go (ctpReset ())
  | "lib", [o, n] => go (ctpLib ⟨o, n, x 0, x 1, x 2, x 3, x 4⟩)
  | "load", [o, n, m, h, i] => go (ctpLoad (o, n, m, h, i))
  | "repr", [o] => go (ctpRepr o)
  | "look", [o, .str n] => go (ctpLook (o, n))
  | "item", [o, n] => go (ctpItem (o, n))
  | "loader", [o, t] => go (ctpLoader (o, t))
  | "find", [o, .str n] => go (ctpFind (o, n))
  | "entry", [o, n] => go (ctpEntry Cp.kinds0 (o, n))
  | "open", [o, n] => go (ctpOpen (o, n))
  | "cast", [o, t] => go (ctpCast (o, t))
  | "string", [p] => go (ctpString (p, x 0))
  | "view", [p, n] => go (ctpView (p, n, x 0))
  | "wstring", [p] => go (ctpWstring (p, x 0))
  | "module", [n] => go (ctpModule n)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
