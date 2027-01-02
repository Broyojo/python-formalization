import PyLean.TextLibs.Fip.WrongFip

/-! Lib/concurrent/futures/interpreter.py: wrong functions that the laws of Fip/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The named arguments are lost. -/
theorem fipCall_wrong1 : ¬Law (FipCall) (fun a => fipCall { a with kw := [] }) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) fipW
theorem fipCall_wrong2 : ¬Law (FipCall) (fun a => fipCall { a with args := V.list [V.list [.int 1]] }) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) fipW
theorem fipCall_wrong3 : ¬Law (FipCall) (fun a => (do let _ ← fipCall a; return .none)) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) fipW
/-- The exception is sent but not raised. -/
theorem fipCall_wrong4 : ¬Law (FipCall) (fun a => passL "ValueError" (fipCall a)) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) (fipBad "ValueError")
theorem fipCall_wrong5 : ¬Law (FipCall) (fun a => sk "put" (fipCall a)) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) (fipBad "ValueError")
theorem fipCall_wrong6 : ¬Law (FipCall) (fun a => sk "print" (fipCall a)) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) (fipBad "ValueError" (oops "NotShareableError" ["Exception"]))
/-- None is sent in the place of the exception. -/
theorem fipCall_wrong7 : ¬Law (FipCall) (fun a => argM "put" (fun _ => [.none]) (fipCall a)) := refutedBy fipCall_iff (⟨.obj 5, .obj 6, V.list [.int 1], [(cs "k", .int 2)]⟩) (fipBad "ValueError")
/-- The initializer is not run. -/
theorem fipPrepare_wrong1 : ¬Law (FipPrepare) (fun a => fipPrepare { a with init := .none }) := refutedBy fipPrepare_iff (⟨.obj 4, .obj 5, V.list [.int 1], .obj 6, V.list [.int 2], dictOf []⟩) fipW
/-- Its arguments are lost. -/
theorem fipPrepare_wrong2 : ¬Law (FipPrepare) (fun a => fipPrepare { a with args := V.list [] }) := refutedBy fipPrepare_iff (⟨.obj 4, .obj 5, V.list [.int 1], .obj 6, V.list [.int 2], dictOf []⟩) fipW
theorem fipPrepare_wrong3 : ¬Law (FipPrepare) (fun a => (do let _ ← fipPrepare a; return V.list [.obj 27, V.list [.obj 6]])) := refutedBy fipPrepare_iff (⟨.obj 4, .obj 5, V.list [.int 1], .obj 6, V.list [.int 2], dictOf []⟩) fipW
/-- A script is taken. -/
theorem fipPrepare_wrong4 : ¬Law (FipPrepare) (fun a => return .none) := refutedBy fipPrepare_iff ⟨.obj 4, st "x = 1", V.list [], .obj 6, V.list [], dictOf []⟩ fipW
theorem fipPrepare_wrong5 : ¬Law (FipPrepare) (fun a => fail (valueX (cs "scripts not supported"))) := refutedBy fipPrepare_iff ⟨.obj 4, st "x = 1", V.list [], .obj 6, V.list [], dictOf []⟩ fipW
theorem fipMake_wrong1 : ¬Law (fun a => FipMake a (.int 1)) (fun a => ns "initdata" (fipMake a (.int 1))) := refutedBy fipMake_iff (.obj 5) fipW
theorem fipMake_wrong2 : ¬Law (fun a => FipMake a (.int 1)) (fun a => ns "interp" (fipMake a (.int 1))) := refutedBy fipMake_iff (.obj 5) fipW
theorem fipMake_wrong3 : ¬Law (fun a => FipMake a (.int 1)) (fun a => ns "results" (fipMake a (.int 1))) := refutedBy fipMake_iff (.obj 5) fipW
theorem fipDel_wrong1 : ¬Law (FipDel) (fun a => sk "finalize" (fipDel a)) := refutedBy fipDel_iff (.obj 5) fipW
theorem fipDel_wrong2 : ¬Law (FipDel) (fun a => return .none) := refutedBy fipDel_iff (.obj 5) fipW
/-- finalize() also without an interpreter -/
theorem fipDel_wrong3 : ¬Law (FipDel) (fun a => (do let _ ← me a "finalize" [] []; return .none)) := refutedBy fipDel_iff (.obj 5) (fipW [] fipNone)
/-- The initializer is not run. -/
theorem fipStart_wrong1 : ¬Law (FipStart) (fun a => sk "run" (fipStart a)) := refutedBy fipStart_iff (.obj 5) (fipW [] fipNone)
theorem fipStart_wrong2 : ¬Law (FipStart) (fun a => argF "interpreters.create_queue" (fun _ => []) (fipStart a)) := refutedBy fipStart_iff (.obj 5) (fipW [] fipNone)
/-- The interpreter stays when the initializer fails. -/
theorem fipStart_wrong3 : ¬Law (FipStart) (fun a => sk "finalize" (fipStart a)) := refutedBy fipStart_iff (.obj 5) (fipW [("run", [oops "ValueError"])] fipNone)
theorem fipStart_wrong4 : ¬Law (FipStart) (fun a => passL "ValueError" (fipStart a)) := refutedBy fipStart_iff (.obj 5) (fipW [("run", [oops "ValueError"])] fipNone)
/-- An interpreter that is there is left and a new one is made. -/
theorem fipStart_wrong5 : ¬Law (FipStart) (fun a => (do let _ ← fn "interpreters.create" []; return .none)) := refutedBy fipStart_iff (.obj 5) fipW
/-- The interpreter stays open. -/
theorem fipEnd_wrong1 : ¬Law (FipEnd) (fun a => sk "close" (fipEnd a)) := refutedBy fipEnd_iff (.obj 5) fipW
theorem fipEnd_wrong2 : ¬Law (FipEnd) (fun a => ns "interp" (fipEnd a)) := refutedBy fipEnd_iff (.obj 5) fipW
theorem fipEnd_wrong3 : ¬Law (FipEnd) (fun a => ns "results" (fipEnd a)) := refutedBy fipEnd_iff (.obj 5) fipW
theorem fipEnd_wrong4 : ¬Law (FipEnd) (fun a => passL "ValueError" (fipEnd a)) := refutedBy fipEnd_iff (.obj 5) (fipW [("close", [oops "ValueError"])])
/-- The task is not handed on. -/
theorem fipRun_wrong1 : ¬Law (FipRun) (fun a => argM "call" (fun l => l.take 2) (fipRun a)) := refutedBy fipRun_iff ((.obj 5, V.list [.int 1, .int 2])) fipW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
