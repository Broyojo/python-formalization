import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Lf.Tape

/-! `lf.*` difftest cases, see difftest/textlibs_logconfig.py -/

namespace PyLean.TextLibs.Lf

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh

def run (fn : String) (j : Json) : Except String Json := runWith (tableIn fW) fn j
end PyLean.TextLibs.Lf
