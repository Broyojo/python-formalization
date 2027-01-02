import PyLean.TextLibs.Pyc.WrongPyc

/-! Lib/_pyrepl/commands.py: wrong functions that the laws of Pyc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pcForward_wrong3 : ¬Law (PcForward) (fun a => pcBackward a) := refutedBy pcForward_iff (.obj 5) pycW
theorem pcBackward_wrong1 : ¬Law (PcBackward) (fun a => ns "pos" (pcBackward a)) := refutedBy pcBackward_iff (.obj 5) pycW
theorem pcBackward_wrong2 : ¬Law (PcBackward) (fun a => setTo "pos" (.int 0) (pcBackward a)) := refutedBy pcBackward_iff (.obj 5) pycW
theorem pcBackward_wrong3 : ¬Law (PcBackward) (fun a => pcForward a) := refutedBy pcBackward_iff (.obj 5) pycW
/-- The argument is not looked at. -/
theorem pcSelf_wrong1 : ¬Law (PcSelf) (fun a => argM "insert" (fun _ => [Ut.listV [st "a"]]) (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) pycW
theorem pcSelf_wrong2 : ¬Law (PcSelf) (fun a => argM "insert" (fun _ => [st "aa"]) (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) pycW
theorem pcSelf_wrong3 : ¬Law (PcSelf) (fun a => sk "insert" (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) pycW
theorem pcSelf_wrong4 : ¬Law (PcSelf) (fun a => sk "insert" (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) (pycW [("paste_mode", yes)])
theorem pcSelf_wrong5 : ¬Law (PcSelf) (fun a => sk "invalidate_buffer" (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) (pycW [("paste_mode", yes)])
theorem pcSelf_wrong6 : ¬Law (PcSelf) (fun a => argM "invalidate_buffer" (fun _ => [.int 0]) (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) (pycW [("paste_mode", yes)])
theorem pcSelf_wrong7 : ¬Law (PcSelf) (fun a => passL "TypeError" (pcSelf a)) := refutedBy pcSelf_iff (.obj 5) (pycW [] [("get_arg", [.ok .none])])
theorem pcNewline_wrong1 : ¬Law (PcNewline) (fun a => argM "insert" (fun _ => [st "\n"]) (pcNewline a)) := refutedBy pcNewline_iff (.obj 5) pycW
theorem pcNewline_wrong2 : ¬Law (PcNewline) (fun a => argM "insert" (fun _ => [Ut.listV [st "\n", st "\n"]]) (pcNewline a)) := refutedBy pcNewline_iff (.obj 5) pycW
theorem pcNewline_wrong3 : ¬Law (PcNewline) (fun a => sk "insert" (pcNewline a)) := refutedBy pcNewline_iff (.obj 5) pycW
theorem pcHelp_wrong1 : ¬Law (PcHelp) (fun a => ns "msg" (pcHelp a)) := refutedBy pcHelp_iff (.obj 5) pycW
/-- The reader goes on meanwhile. -/
theorem pcHelp_wrong2 : ¬Law (PcHelp) (fun a => sk "suspend" (pcHelp a)) := refutedBy pcHelp_iff (.obj 5) pycW
theorem pcHelp_wrong3 : ¬Law (PcHelp) (fun a => sk "invalidate_prompt" (pcHelp a)) := refutedBy pcHelp_iff (.obj 5) pycW
/-- The helper is not called. -/
theorem pcHelp_wrong4 : ¬Law (PcHelp) (fun a => setTo "msg" (.obj 25) (pcHelp a)) := refutedBy pcHelp_iff (.obj 5) pycW
/-- What is pending is not shown. -/
theorem pcBadKey_wrong1 : ¬Law (PcBadKey) (fun a => argM "error" (fun _ => [st "`'a' not bound"]) (pcBadKey a)) := refutedBy pcBadKey_iff (.obj 5) pycW
/-- repr() is not used. -/
theorem pcBadKey_wrong2 : ¬Law (PcBadKey) (fun a => argM "error" (fun _ => [st "`ad' not bound"]) (pcBadKey a)) := refutedBy pcBadKey_iff (.obj 5) pycW
theorem pcBadKey_wrong3 : ¬Law (PcBadKey) (fun a => sk "getpending" (pcBadKey a)) := refutedBy pcBadKey_iff (.obj 5) pycW
theorem pcBadKey_wrong4 : ¬Law (PcBadKey) (fun a => sk "error" (pcBadKey a)) := refutedBy pcBadKey_iff (.obj 5) pycW
theorem pcBadCommand_wrong1 : ¬Law (PcBadCommand) (fun a => argM "error" (fun _ => [st "command `'left'' not known"]) (pcBadCommand a)) := refutedBy pcBadCommand_iff (.obj 5) pycW
/-- The event is shown. -/
theorem pcBadCommand_wrong2 : ¬Law (PcBadCommand) (fun a => argM "error" (fun _ => [st "command `a' not known"]) (pcBadCommand a)) := refutedBy pcBadCommand_iff (.obj 5) pycW
theorem pcBadCommand_wrong3 : ¬Law (PcBadCommand) (fun a => sk "error" (pcBadCommand a)) := refutedBy pcBadCommand_iff (.obj 5) pycW
theorem pcHistory_wrong1 : ¬Law (PcHistory) (fun a => sk "clear" (pcHistory a)) := refutedBy pcHistory_iff (.obj 5) pycW
theorem pcHistory_wrong2 : ¬Law (PcHistory) (fun a => sk "restore" (pcHistory a)) := refutedBy pcHistory_iff (.obj 5) pycW
theorem pcHistory_wrong3 : ¬Law (PcHistory) (fun a => sk "prepare" (pcHistory a)) := refutedBy pcHistory_iff (.obj 5) pycW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
