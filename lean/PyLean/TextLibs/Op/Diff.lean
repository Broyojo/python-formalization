import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Op.Table

/-! `op.*` difftest cases, see difftest/textlibs_optparse.py -/

namespace PyLean.TextLibs.Op

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh

def run (fn : String) (j : Json) : Except String Json := runWith (tableIn oW) fn j
end PyLean.TextLibs.Op
