import PyLean.TextLibs.Pyc.WrongPyc

/-! Lib/_pyrepl/commands.py: wrong functions that the laws of Pyc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pcSuspend_wrong2 : ¬Law (PcSuspend) (fun a => sk "finish" (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
/-- The place is not set again. -/
theorem pcSuspend_wrong3 : ¬Law (PcSuspend) (fun a => ns "pos" (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
theorem pcSuspend_wrong4 : ¬Law (PcSuspend) (fun a => argF "os.kill" (fun _ => [.int 12, .int 20]) (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
theorem pcSuspend_wrong5 : ¬Law (PcSuspend) (fun a => sk "invalidate_full" (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
theorem pcSuspend_wrong6 : ¬Law (PcSuspend) (fun a => argM "sync_rendered_screen" (fun l => l.take 1) (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
theorem pcSuspend_wrong7 : ¬Law (PcSuspend) (fun a => sk "sync_rendered_screen" (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
/-- It goes two steps at once. -/
theorem pcLeft_wrong1 : ¬Law (PcLeft) (fun a => setTo "pos" (.int 0) (pcLeft a)) := refutedBy pcLeft_iff (.obj 5) pycW
theorem pcLeft_wrong2 : ¬Law (PcLeft) (fun a => argM "get_arg" (fun _ => [.int 1]) (pcLeft a)) := refutedBy pcLeft_iff (.obj 5) pycW
/-- The start of the buffer is not told. -/
theorem pcLeft_wrong3 : ¬Law (PcLeft) (fun a => sk "error" (pcLeft a)) := refutedBy pcLeft_iff (.obj 5) (pycW [("pos", .ok (.int 0))])
theorem pcLeft_wrong4 : ¬Law (PcLeft) (fun a => pcRight a) := refutedBy pcLeft_iff (.obj 5) pycW
/-- It goes past the end. -/
theorem pcRight_wrong1 : ¬Law (PcRight) (fun a => setTo "pos" (.int 4) (pcRight a)) := refutedBy pcRight_iff (.obj 5) pycW
/-- The end of the buffer is not told. -/
theorem pcRight_wrong2 : ¬Law (PcRight) (fun a => sk "error" (pcRight a)) := refutedBy pcRight_iff (.obj 5) (pycW [("pos", .ok (.int 3))])
theorem pcRight_wrong3 : ¬Law (PcRight) (fun a => argM "error" (fun _ => [st "start of buffer"]) (pcRight a)) := refutedBy pcRight_iff (.obj 5) (pycW [("pos", .ok (.int 3))])
theorem pcRight_wrong4 : ¬Law (PcRight) (fun a => pcLeft a) := refutedBy pcRight_iff (.obj 5) pycW
/-- The start of the buffer is taken. -/
theorem pcBol_wrong1 : ¬Law (PcBol) (fun a => setTo "pos" (.int 0) (pcBol a)) := refutedBy pcBol_iff (.obj 5) pycW
theorem pcBol_wrong2 : ¬Law (PcBol) (fun a => ns "pos" (pcBol a)) := refutedBy pcBol_iff (.obj 5) pycW
theorem pcBol_wrong3 : ¬Law (PcBol) (fun a => pcEol a) := refutedBy pcBol_iff (.obj 5) pycW
/-- It stands after the newline. -/
theorem pcEol_wrong1 : ¬Law (PcEol) (fun a => setTo "pos" (.int 4) (pcEol a)) := refutedBy pcEol_iff (.obj 5) pycW
theorem pcEol_wrong2 : ¬Law (PcEol) (fun a => ns "pos" (pcEol a)) := refutedBy pcEol_iff (.obj 5) pycW
theorem pcEol_wrong3 : ¬Law (PcEol) (fun a => pcBol a) := refutedBy pcEol_iff (.obj 5) pycW
theorem pcHome_wrong1 : ¬Law (PcHome) (fun a => setTo "pos" (.int 1) (pcHome a)) := refutedBy pcHome_iff (.obj 5) pycW
theorem pcHome_wrong2 : ¬Law (PcHome) (fun a => ns "pos" (pcHome a)) := refutedBy pcHome_iff (.obj 5) pycW
theorem pcHome_wrong3 : ¬Law (PcHome) (fun a => pcBol a) := refutedBy pcHome_iff (.obj 5) pycW
/-- It stands on the last character. -/
theorem pcEnd_wrong1 : ¬Law (PcEnd) (fun a => setTo "pos" (.int 2) (pcEnd a)) := refutedBy pcEnd_iff (.obj 5) pycW
theorem pcEnd_wrong2 : ¬Law (PcEnd) (fun a => ns "pos" (pcEnd a)) := refutedBy pcEnd_iff (.obj 5) pycW
theorem pcEnd_wrong3 : ¬Law (PcEnd) (fun a => pcEol a) := refutedBy pcEnd_iff (.obj 5) pycW
theorem pcForward_wrong1 : ¬Law (PcForward) (fun a => ns "pos" (pcForward a)) := refutedBy pcForward_iff (.obj 5) pycW
theorem pcForward_wrong2 : ¬Law (PcForward) (fun a => setTo "pos" (.int 4) (pcForward a)) := refutedBy pcForward_iff (.obj 5) pycW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
