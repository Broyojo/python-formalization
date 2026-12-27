import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Lh.Tape

/-! `lh.*` difftest cases, see difftest/textlibs_loghandlers.py -/

namespace PyLean.TextLibs.Lh

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh

def run (fn : String) (j : Json) : Except String Json := runWith (tableIn hW) fn j
end PyLean.TextLibs.Lh
