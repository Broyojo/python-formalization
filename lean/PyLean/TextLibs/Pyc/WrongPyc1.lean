import PyLean.TextLibs.Pyc.WrongPyc

/-! Lib/_pyrepl/commands.py: wrong functions that the laws of Pyc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pcInit_wrong1 : ¬Law (fun p : V × PcNew => PcInit p.1 p.2) (fun a => ns "event" (pcInit a.1 a.2)) := refutedBy pcInit_iff (.obj 5, ⟨.obj 6, st "n", .obj 7⟩) pycW
theorem pcInit_wrong2 : ¬Law (fun p : V × PcNew => PcInit p.1 p.2) (fun a => ns "event_name" (pcInit a.1 a.2)) := refutedBy pcInit_iff (.obj 5, ⟨.obj 6, st "n", .obj 7⟩) pycW
theorem pcInit_wrong3 : ¬Law (fun p : V × PcNew => PcInit p.1 p.2) (fun a => ns "reader" (pcInit a.1 a.2)) := refutedBy pcInit_iff (.obj 5, ⟨.obj 6, st "n", .obj 7⟩) pycW
/-- The name and the event are exchanged. -/
theorem pcInit_wrong4 : ¬Law (fun p : V × PcNew => PcInit p.1 p.2) (fun a => pcInit a.1 ⟨a.2.reader, a.2.event, a.2.name⟩) := refutedBy pcInit_iff (.obj 5, ⟨.obj 6, st "n", .obj 7⟩) pycW
theorem pcDo_wrong1 : ¬Law (PcDo) (fun a => (do let _ ← rd a "reader"; return .none)) := refutedBy pcDo_iff (.obj 5) pycW
theorem pcDo_wrong2 : ¬Law (PcDo) (fun a => (return .bool true)) := refutedBy pcDo_iff (.obj 5) pycW
theorem pcDo_wrong3 : ¬Law (PcDo) (fun a => (fail (builtinX "NotImplementedError" ["RuntimeError"] []))) := refutedBy pcDo_iff (.obj 5) pycW
theorem pcKill_wrong1 : ¬Law (PcKill) (fun a => argF "issubclass" (fun _ => [.obj 5, cls "YankCommand"]) (pcKill a)) := refutedBy pcKill_iff (.obj 5) pycW
theorem pcKill_wrong2 : ¬Law (PcKill) (fun a => (return .bool true)) := refutedBy pcKill_iff (.obj 5) pycW
/-- None is asked too. -/
theorem pcKill_wrong3 : ¬Law (PcKill) (fun a => (do fn "issubclass" [a, cls "KillCommand"])) := refutedBy pcKill_iff .none pycW
theorem pcKill_wrong4 : ¬Law (PcKill) (fun a => (do let _ ← pcKill a; return .bool false)) := refutedBy pcKill_iff (.obj 5) pycW
theorem pcYankIs_wrong1 : ¬Law (PcYankIs) (fun a => argF "issubclass" (fun _ => [.obj 5, cls "KillCommand"]) (pcYankIs a)) := refutedBy pcYankIs_iff (.obj 5) pycW
theorem pcYankIs_wrong2 : ¬Law (PcYankIs) (fun a => (return .bool true)) := refutedBy pcYankIs_iff (.obj 5) pycW
theorem pcYankIs_wrong3 : ¬Law (PcYankIs) (fun a => (do fn "issubclass" [a, cls "YankCommand"])) := refutedBy pcYankIs_iff .none pycW
theorem pcYankIs_wrong4 : ¬Law (PcYankIs) (fun a => (do let _ ← pcYankIs a; return .bool false)) := refutedBy pcYankIs_iff (.obj 5) pycW
/-- The digits before are lost. -/
theorem pcDigit_wrong1 : ¬Law (PcDigit) (fun a => setTo "arg" (.int 5) (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycAt 4 "5")
theorem pcDigit_wrong2 : ¬Law (PcDigit) (fun a => setTo "arg" (.int 9) (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycAt 4 "5")
theorem pcDigit_wrong3 : ¬Law (PcDigit) (fun a => sk "invalidate_prompt" (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycAt 4 "5")
/-- A digit after a minus makes the number greater. -/
theorem pcDigit_wrong4 : ¬Law (PcDigit) (fun a => setTo "arg" (.int (-35)) (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycAt (-4) "5")
/-- A minus begins anew. -/
theorem pcDigit_wrong5 : ¬Law (PcDigit) (fun a => setTo "arg" (.int (-1)) (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycAt 4 "-")
/-- A minus alone is 0. -/
theorem pcDigit_wrong6 : ¬Law (PcDigit) (fun a => setTo "arg" (.int 0) (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycW [("event", .ok (Ut.listV [st "-"]))])
theorem pcDigit_wrong7 : ¬Law (PcDigit) (fun a => setTo "arg" (.int 50) (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycW [("event", .ok (Ut.listV [st "5"]))])
/-- Another key is left out. -/
theorem pcDigit_wrong8 : ¬Law (PcDigit) (fun a => passL "ValueError" (pcDigit a)) := refutedBy pcDigit_iff (.obj 5) (pycAt 4 "x")
theorem pcClear_wrong1 : ¬Law (PcClear) (fun a => sk "clear" (pcClear a)) := refutedBy pcClear_iff (.obj 5) pycW
theorem pcClear_wrong2 : ¬Law (PcClear) (fun a => sk "invalidate_full" (pcClear a)) := refutedBy pcClear_iff (.obj 5) pycW
theorem pcClear_wrong3 : ¬Law (PcClear) (fun a => sk "trace" (pcClear a)) := refutedBy pcClear_iff (.obj 5) pycW
/-- The order is turned round. -/
theorem pcClear_wrong4 : ¬Law (PcClear) (fun a => (do let r ← rd a "reader"; let _ ← fn "trace" [st "command.clear_screen"]; let _ ← me r "invalidate_full"; let c ← rd r "console"; let _ ← me c "clear"; return .none)) := refutedBy pcClear_iff (.obj 5) pycW
theorem pcRefresh_wrong1 : ¬Law (PcRefresh) (fun a => sk "invalidate_full" (pcRefresh a)) := refutedBy pcRefresh_iff (.obj 5) pycW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
