import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Lg.Table

/-! `lg.*` difftest cases, see difftest/textlibs_logging.py -/

namespace PyLean.TextLibs.Lg

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh

def run (fn : String) (j : Json) : Except String Json := runWith (tableIn lW) fn j
end PyLean.TextLibs.Lg
