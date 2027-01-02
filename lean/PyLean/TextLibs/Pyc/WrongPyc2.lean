import PyLean.TextLibs.Pyc.WrongPyc

/-! Lib/_pyrepl/commands.py: wrong functions that the laws of Pyc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pcRefresh_wrong2 : ¬Law (PcRefresh) (fun a => sk "trace" (pcRefresh a)) := refutedBy pcRefresh_iff (.obj 5) pycW
theorem pcRefresh_wrong3 : ¬Law (PcRefresh) (fun a => argF "trace" (fun _ => [st "command.repaint"]) (pcRefresh a)) := refutedBy pcRefresh_iff (.obj 5) pycW
theorem pcRepaint_wrong1 : ¬Law (PcRepaint) (fun a => sk "repaint" (pcRepaint a)) := refutedBy pcRepaint_iff (.obj 5) pycW
theorem pcRepaint_wrong2 : ¬Law (PcRepaint) (fun a => sk "invalidate_full" (pcRepaint a)) := refutedBy pcRepaint_iff (.obj 5) pycW
theorem pcRepaint_wrong3 : ¬Law (PcRepaint) (fun a => argF "trace" (fun _ => [st "command.refresh"]) (pcRepaint a)) := refutedBy pcRepaint_iff (.obj 5) pycW
/-- All lines before are taken. -/
theorem pcDiscard_wrong1 : ¬Law (PcDiscard) (fun a => argM "kill_range" (fun _ => [.int 0, .int 2]) (pcDiscard a)) := refutedBy pcDiscard_iff (.obj 5) pycW
/-- The whole line is taken. -/
theorem pcDiscard_wrong2 : ¬Law (PcDiscard) (fun a => argM "kill_range" (fun _ => [.int 1, .int 3]) (pcDiscard a)) := refutedBy pcDiscard_iff (.obj 5) pycW
theorem pcDiscard_wrong3 : ¬Law (PcDiscard) (fun a => argM "kill_range" (fun _ => [.int 2, .int 1]) (pcDiscard a)) := refutedBy pcDiscard_iff (.obj 5) pycW
/-- The word after the cursor is taken. -/
theorem pcRubout_wrong1 : ¬Law (PcRubout) (fun a => argM "kill_range" (fun _ => [.int 2, .int 3]) (pcRubout a)) := refutedBy pcRubout_iff (.obj 5) pycW
/-- The argument is not looked at. -/
theorem pcRubout_wrong2 : ¬Law (PcRubout) (fun a => (do let r ← rd a "reader"; let _ ← me r "get_arg"; let b ← me r "bow"; let p ← rd r "pos"; let _ ← me a "kill_range" [b, p]; return .none)) := refutedBy pcRubout_iff (.obj 5) pycW
theorem pcRubout_wrong3 : ¬Law (PcRubout) (fun a => (do let r ← rd a "reader"; let _ ← me r "get_arg"; return .none)) := refutedBy pcRubout_iff (.obj 5) pycW
theorem pcRubout_wrong4 : ¬Law (PcRubout) (fun a => passL "TypeError" (pcRubout a)) := refutedBy pcRubout_iff (.obj 5) (pycW [] [("get_arg", [.ok .none])])
/-- The word before the cursor is taken. -/
theorem pcKillWord_wrong1 : ¬Law (PcKillWord) (fun a => argM "kill_range" (fun _ => [.int 1, .int 2]) (pcKillWord a)) := refutedBy pcKillWord_iff (.obj 5) pycW
theorem pcKillWord_wrong2 : ¬Law (PcKillWord) (fun a => (do let r ← rd a "reader"; let _ ← me r "get_arg"; let p ← rd r "pos"; let b ← me r "eow"; let _ ← me a "kill_range" [p, b]; return .none)) := refutedBy pcKillWord_iff (.obj 5) pycW
theorem pcKillWord_wrong3 : ¬Law (PcKillWord) (fun a => passL "TypeError" (pcKillWord a)) := refutedBy pcKillWord_iff (.obj 5) (pycW [] [("get_arg", [.ok .none])])
/-- The oldest text comes back. -/
theorem pcYank_wrong1 : ¬Law (PcYank) (fun a => argM "insert" (fun _ => [st "x"]) (pcYank a)) := refutedBy pcYank_iff (.obj 5) pycW
theorem pcYank_wrong2 : ¬Law (PcYank) (fun a => argM "insert" (fun _ => [Ut.listV [st "x", st "y"]]) (pcYank a)) := refutedBy pcYank_iff (.obj 5) pycW
theorem pcYank_wrong3 : ¬Law (PcYank) (fun a => sk "error" (pcYank a)) := refutedBy pcYank_iff (.obj 5) (pycW [("kill_ring", .ok (Ut.listV []))])
theorem pcYank_wrong4 : ¬Law (PcYank) (fun a => (do let _ ← pcYank a; fail (builtinX "IndexError" ["LookupError"] (cs "x")))) := refutedBy pcYank_iff (.obj 5) (pycW [("kill_ring", .ok (Ut.listV []))])
theorem pcInterrupt_wrong1 : ¬Law (PcInterrupt) (fun a => argF "os.kill" (fun _ => [.int 12, .int 15]) (pcInterrupt a)) := refutedBy pcInterrupt_iff (.obj 5) pycW
/-- The whole group gets the signal. -/
theorem pcInterrupt_wrong2 : ¬Law (PcInterrupt) (fun a => argF "os.kill" (fun _ => [.int 0, .int 2]) (pcInterrupt a)) := refutedBy pcInterrupt_iff (.obj 5) pycW
/-- The terminal stays as it is. -/
theorem pcInterrupt_wrong3 : ¬Law (PcInterrupt) (fun a => sk "finish" (pcInterrupt a)) := refutedBy pcInterrupt_iff (.obj 5) pycW
theorem pcInterrupt_wrong4 : ¬Law (PcInterrupt) (fun a => (do let _ ← pcInterrupt a; fail ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩)) := refutedBy pcInterrupt_iff (.obj 5) pycW
theorem pcCtrlC_wrong1 : ¬Law (PcCtrlC) (fun a => sk "finish" (pcCtrlC a)) := refutedBy pcCtrlC_iff (.obj 5) pycW
/-- Nothing is raised. -/
theorem pcCtrlC_wrong2 : ¬Law (PcCtrlC) (fun a => passL "KeyboardInterrupt" (pcCtrlC a)) := refutedBy pcCtrlC_iff (.obj 5) pycW
theorem pcCtrlC_wrong3 : ¬Law (PcCtrlC) (fun a => (fail ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩)) := refutedBy pcCtrlC_iff (.obj 5) pycW
theorem pcCtrlC_wrong4 : ¬Law (PcCtrlC) (fun a => (do match ← tryL (pcCtrlC a) ["BaseException"] with | .inl _ => fail (builtinX "EOFError" [] []) | .inr v => return v)) := refutedBy pcCtrlC_iff (.obj 5) pycW
/-- The terminal is not made ready again. -/
theorem pcSuspend_wrong1 : ¬Law (PcSuspend) (fun a => sk "prepare" (pcSuspend a)) := refutedBy pcSuspend_iff (.obj 5) pycW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
