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
theorem fipPrepare_wrong1 : ¬Law (FipPrepare) (fun a => fipPrepare { a with init := .none }) := refutedBy fipPrepare_iff ⟨.obj 4, .obj 5, V.list [.int 1]⟩ fipW
/-- Its arguments are lost. -/
theorem fipPrepare_wrong2 : ¬Law (FipPrepare) (fun a => fipPrepare { a with args := V.list [] }) := refutedBy fipPrepare_iff ⟨.obj 4, .obj 5, V.list [.int 1]⟩ fipW
/-- One context is made here, for all workers. -/
theorem fipPrepare_wrong3 : ¬Law (FipPrepare) (fun a => (do let c ← app a.cls_ [V.list [a.init, a.args, dictOf []]]; return V.list [c, .meth (cs "resolve_task")])) := refutedBy fipPrepare_iff ⟨.obj 4, .obj 5, V.list [.int 1]⟩ fipW
/-- A script as initializer is refused only when a worker asks for its context. -/
theorem fipPrepare_wrong4 : ¬Law (FipPrepare) (fun a => return fipMade a.cls_ (V.list [a.init, a.args, dictOf []])) := refutedBy fipPrepare_iff ⟨.obj 4, st "x = 1", V.list []⟩ fipW
theorem fipPrepare_wrong5 : ¬Law (FipPrepare) (fun a => fail (valueX (cs "scripts not supported"))) := refutedBy fipPrepare_iff ⟨.obj 4, st "x = 1", V.list []⟩ fipW
theorem fipPrepare_wrong6 : ¬Law (FipPrepare) (fun a => (do let d ← fipInit a.init a.args; return V.list [.meth (cs "resolve_task"), V.list [.meth (cs "create_context"), a.cls_, d]])) := refutedBy fipPrepare_iff ⟨.obj 4, .obj 5, V.list [.int 1]⟩ fipW
/-- The initdata is lost. -/
theorem fipCreate_wrong1 : ¬Law (FipCreate) (fun a => fipCreate (a.1, .none)) := refutedBy fipCreate_iff (.obj 4, V.list [.obj 5]) fipW
/-- An object that was there before is given. -/
theorem fipCreate_wrong2 : ¬Law (FipCreate) (fun a => return .obj 27) := refutedBy fipCreate_iff (.obj 4, V.list [.obj 5]) fipW
theorem fipCreate_wrong3 : ¬Law (FipCreate) (fun a => (do let _ ← fipCreate a; fipCreate a)) := refutedBy fipCreate_iff (.obj 4, V.list [.obj 5]) fipW
/-- The named arguments are lost. -/
theorem fipTask_wrong1 : ¬Law (fun a => FipTask a (V.list [.int 2]) (dictOf [])) (fun a => return V.list [a, V.list [.int 2]]) := refutedBy fipTask_iff (.obj 6) fipW
theorem fipTask_wrong2 : ¬Law (fun a => FipTask a (V.list [.int 2]) (dictOf [])) (fun a => return V.list [a, dictOf [], V.list [.int 2]]) := refutedBy fipTask_iff (.obj 6) fipW
/-- A script is taken. -/
theorem fipTask_wrong3 : ¬Law (fun a => FipTask a (V.list [.int 2]) (dictOf [])) (fun a => return V.list [a, V.list [.int 2], dictOf []]) := refutedBy fipTask_iff (st "x = 1") fipW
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
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
