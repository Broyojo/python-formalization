import PyLean.TextLibs.Esf.Model
import PyLean.TextLibs.Cpr.Diff

/-! Handler for the cases of difftest/textlibs_encsearch.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/encodings/__init__.py -/
def kopEsf (_ : Json) (s : String) (args : List V) : Except String (M V) :=
  match s, args with
  | "ES.search", [e] => return total fun w s => (esfSearch e).run 3000 w s
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
