import PyLean.TextLibs.Tmt.Model
import PyLean.TextLibs.Ctp.Diff

/-! Handler for the cases of difftest/textlibs_timeitmod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/timeit.py; `x i` is the i-th argument that may be left out. -/
def kopTmt (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "TM." then throw s else
  match (s.drop 3).toString, args with
  | "reindent", [t, n] => go (tmtReindent (t, n))
  | "init", [o] => go (tmtInit ⟨o, x 0, x 1, x 2, x 3⟩)
  | "exc", [o, k] => go (tmtExc ⟨o, x 0, ctpNames k⟩)
  | "timeit", [o] => go (tmtTimeit (o, x 0))
  | "repeat", [o] => go (tmtRepeat (o, x 0, x 1))
  | "auto", [o] => go (tmtAuto (o, x 0, x 1))
  | "call", [] => go (tmtCall ⟨x 0, x 1, x 2, none, x 3, x 4⟩)
  | "calls", [] => go (tmtCalls ⟨x 0, x 1, x 2, x 3, x 4, x 5⟩)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
