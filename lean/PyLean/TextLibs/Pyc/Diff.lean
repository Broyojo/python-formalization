import PyLean.TextLibs.Pyc.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_pyreplcommands.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/_pyrepl/commands.py -/
def kopPyc (_j : Json) (s : String) (args : List V) : Except String (M V) := do
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "PC." then throw s else
  match (s.drop 3).toString, args with
  | "init", [o, r, n, e] => go (pcInit o ⟨r, n, e⟩)
  | "do", [o] => go (pcDo o)
  | "accept", [o] => go (pcDo o)
  | "kill", [o] => go (pcKill o)
  | "yankis", [o] => go (pcYankIs o)
  | "digit", [o] => go (pcDigit o)
  | "clear", [o] => go (pcClear o)
  | "refresh", [o] => go (pcRefresh o)
  | "repaint", [o] => go (pcRepaint o)
  | "discard", [o] => go (pcDiscard o)
  | "rubout", [o] => go (pcRubout o)
  | "backrub", [o] => go (pcRubout o)
  | "killword", [o] => go (pcKillWord o)
  | "yank", [o] => go (pcYank o)
  | "interrupt", [o] => go (pcInterrupt o)
  | "ctrlc", [o] => go (pcCtrlC o)
  | "suspend", [o] => go (pcSuspend o)
  | "left", [o] => go (pcLeft o)
  | "right", [o] => go (pcRight o)
  | "bol", [o] => go (pcBol o)
  | "eol", [o] => go (pcEol o)
  | "home", [o] => go (pcHome o)
  | "end", [o] => go (pcEnd o)
  | "forward", [o] => go (pcForward o)
  | "backward", [o] => go (pcBackward o)
  | "self", [o] => go (pcSelf o)
  | "newline", [o] => go (pcNewline o)
  | "help", [o] => go (pcHelp o)
  | "badkey", [o] => go (pcBadKey o)
  | "badcommand", [o] => go (pcBadCommand o)
  | "history", [o] => go (pcHistory o)
  | "paste", [o] => go (pcPaste o)
  | "bracketed", [o] => go (pcBracketed o)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
