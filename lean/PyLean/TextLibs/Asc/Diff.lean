import PyLean.TextLibs.Asc.Model
import PyLean.TextLibs.Sgn.Diff

/-! Handler for the cases of difftest/textlibs_cursesascii.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/curses/ascii.py -/
def kopAsc (_j : Json) (s : String) (args : List V) : Except String (M V) := do
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "AS." then throw s else
  match (s.drop 3).toString, args with
  | "_ctoi", [c] => go (ascCode c)
  | "isalnum", [c] => go (ascAlnum c)
  | "isalpha", [c] => go (ascAlpha c)
  | "isascii", [c] => go (ascAscii c)
  | "isblank", [c] => go (ascBlank c)
  | "iscntrl", [c] => go (ascCntrl c)
  | "isdigit", [c] => go (ascDigit c)
  | "isgraph", [c] => go (ascGraph c)
  | "islower", [c] => go (ascLower c)
  | "isprint", [c] => go (ascPrint c)
  | "ispunct", [c] => go (ascPunct c)
  | "isspace", [c] => go (ascSpace c)
  | "isupper", [c] => go (ascUpper c)
  | "isxdigit", [c] => go (ascXdigit c)
  | "isctrl", [c] => go (ascCtrl c)
  | "ismeta", [c] => go (ascMeta c)
  | "ascii", [c] => go (ascBits "&" 127 c)
  | "ctrl", [c] => go (ascBits "&" 31 c)
  | "alt", [c] => go (ascBits "|" 128 c)
  | "unctrl", [c] => go (ascUnctrl c)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
