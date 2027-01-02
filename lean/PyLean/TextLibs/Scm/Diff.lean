import PyLean.TextLibs.Scm.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_sysmain.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/sysconfig/__main__.py; `x i` is the i-th argument that may be left out. -/
def kopScm (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "SM." then throw s else
  match (s.drop 3).toString, args with
  | "make", [e, f] => go (scmMake (((pairsIn e).getD []).filterMap fun p => (hmaText p.1).bind fun k => (hmaText p.2).map fun v => (k, v)) ⟨f, x 0, x 1⟩)
  | "show", [d, f] => go (scmShow d f)
  | "dir", [] => go (scmDir ())
  | "json", [] => go (scmJson ())
  | "all", [b] => go (scmAll (b == .bool true))
  | "dump", [t, d] => go (scmDump t d)
  | "main", [] => go (scmMain ())
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
