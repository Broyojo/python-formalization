import PyLean.TextLibs.Cii.WrongCii

/-! Lib/concurrent/interpreters/__init__.py: wrong functions that the laws of Cii/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ciiCallee_wrong4 : ¬Law (fun a => CiiCallee a (.obj 6, V.list [.int 1], dictOf [])) (fun a => passL "ExecutionFailed" (ciiCallee a (.obj 6, V.list [.int 1], dictOf []))) := refutedBy ciiCallee_iff (.obj 5) (ciiW [("_interpreters.call", [.ok (V.list [.none, .obj 38])])])
theorem ciiCall_wrong1 : ¬Law (CiiCall) (fun a => ciiCall { a with kw := [] }) := refutedBy ciiCall_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
theorem ciiCall_wrong2 : ¬Law (CiiCall) (fun a => ciiCall { a with args := [] }) := refutedBy ciiCall_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
/-- The arguments are spread. -/
theorem ciiCall_wrong3 : ¬Law (CiiCall) (fun a => (do let f ← rd a.self "_call"; app f (a.func :: a.args) a.kw)) := refutedBy ciiCall_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
theorem ciiCall_wrong4 : ¬Law (CiiCall) (fun a => (do let _ ← ciiCall a; return .none)) := refutedBy ciiCall_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
/-- The thread does not run. -/
theorem ciiThread_wrong1 : ¬Law (CiiThread) (fun a => sk "start" (ciiThread a)) := refutedBy ciiThread_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
theorem ciiThread_wrong2 : ¬Law (CiiThread) (fun a => ciiThread { a with kw := [] }) := refutedBy ciiThread_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
theorem ciiThread_wrong3 : ¬Law (CiiThread) (fun a => ciiThread { a with args := [] }) := refutedBy ciiThread_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
theorem ciiThread_wrong4 : ¬Law (CiiThread) (fun a => (do let _ ← ciiThread a; return .none)) := refutedBy ciiThread_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
theorem ciiThread_wrong5 : ¬Law (CiiThread) (fun a => argK "threading.Thread" (fun l => l ++ [(cs "daemon", .bool true)]) (ciiThread a)) := refutedBy ciiThread_iff ⟨.obj 5, .obj 6, [.int 1], [(cs "k", .int 2)]⟩ ciiW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
