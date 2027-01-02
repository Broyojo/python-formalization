import PyLean.TextLibs.Fip.WrongFip

/-! Lib/concurrent/futures/interpreter.py: wrong functions that the laws of Fip/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem fipRun_wrong2 : ¬Law (FipRun) (fun a => argM "call" (fun l => l.drop 1) (fipRun a)) := refutedBy fipRun_iff ((.obj 5, V.list [.int 1, .int 2])) fipW
theorem fipRun_wrong3 : ¬Law (FipRun) (fun a => (do let _ ← fipRun a; return .none)) := refutedBy fipRun_iff ((.obj 5, V.list [.int 1, .int 2])) fipW
/-- The failure is lost. -/
theorem fipRun_wrong4 : ¬Law (FipRun) (fun a => passL "ExecutionFailed" (fipRun a)) := refutedBy fipRun_iff ((.obj 5, V.list [.int 1, .int 2])) (fipW [("call", [oops "ExecutionFailed" ["Exception"]])])
theorem fipRun_wrong5 : ¬Law (FipRun) (fun a => passL "ValueError" (fipRun a)) := refutedBy fipRun_iff ((.obj 5, V.list [.int 1, .int 2])) (fipW [("call", [oops "ExecutionFailed" ["Exception"]]), ("get", [.ok (excObj (builtinX "ValueError" [] (cs "m")))])])
theorem fipContext_wrong1 : ¬Law (fun a => FipContext a (V.list [])) (fun a => fn "WorkerContext.prepare" [a]) := refutedBy fipContext_iff (.obj 5) fipW
theorem fipContext_wrong2 : ¬Law (fun a => FipContext a (V.list [])) (fun a => fn "WorkerContext.prepare" [V.list [], a]) := refutedBy fipContext_iff (.obj 5) fipW
theorem fipContext_wrong3 : ¬Law (fun a => FipContext a (V.list [])) (fun a => (do let _ ← fipContext a (V.list []); return .none)) := refutedBy fipContext_iff (.obj 5) fipW
/-- There is no number. -/
theorem fipPool_wrong1 : ¬Law (fun a => FipPool a {}) (fun a => fipPool a { prefix_ := some (st "InterpreterPoolExecutor") }) := refutedBy fipPool_iff (.obj 5) fipW
/-- Another default -/
theorem fipPool_wrong2 : ¬Law (fun a => FipPool a {}) (fun a => fipPool a { workers := some (.int 1) }) := refutedBy fipPool_iff (.obj 5) fipW
theorem fipPool_wrong3 : ¬Law (fun a => FipPool a {}) (fun a => fipPool a { init := some (V.list []), args := some .none }) := refutedBy fipPool_iff (.obj 5) fipW
theorem fipPool_wrong4 : ¬Law (fun a => FipPool a {}) (fun a => (do let _ ← (fipPool a {}); return a)) := refutedBy fipPool_iff (.obj 5) fipW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
