import PyLean.TextLibs.Cii.WrongCii

/-! Lib/concurrent/interpreters/__init__.py: wrong functions that the laws of Cii/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Each error is left out. -/
theorem ciiDecref_wrong5 : ¬Law (fun a => CiiDecref a {}) (fun a => passL "ValueError" (ciiDecref a {})) := refutedBy ciiDecref_iff (.obj 5) (ciiW [("_interpreters.decref", [oops "ValueError" ["Exception"]])])
theorem ciiIdOf_wrong1 : ¬Law (CiiIdOf) (fun a => rd a "id") := refutedBy ciiIdOf_iff (.obj 5) ciiW
theorem ciiIdOf_wrong2 : ¬Law (CiiIdOf) (fun a => (do let _ ← rd a "_id"; return st "3")) := refutedBy ciiIdOf_iff (.obj 5) ciiW
/-- The id is not read. -/
theorem ciiIdOf_wrong3 : ¬Law (CiiIdOf) (fun a => return .int 3) := refutedBy ciiIdOf_iff (.obj 5) ciiW
/-- The number is given. -/
theorem ciiWord_wrong1 : ¬Law (CiiWord) (fun a => rd a "_whence") := refutedBy ciiWord_iff (.obj 5) ciiW
theorem ciiWord_wrong2 : ¬Law (CiiWord) (fun a => (do let _ ← ciiWord a; return st "C-API")) := refutedBy ciiWord_iff (.obj 5) ciiW
/-- Another number is an unknown origin. -/
theorem ciiWord_wrong3 : ¬Law (CiiWord) (fun a => (do let _ ← rd a "_whence"; return st "unknown")) := refutedBy ciiWord_iff (.obj 5) (ciiW [] [("_whence", .ok (.int 6))])
theorem ciiRuns_wrong1 : ¬Law (CiiRuns) (fun a => argF "_interpreters.is_running" (fun _ => [.obj 5]) (ciiRuns a)) := refutedBy ciiRuns_iff (.obj 5) ciiW
theorem ciiRuns_wrong2 : ¬Law (CiiRuns) (fun a => (do let _ ← ciiRuns a; return .bool false)) := refutedBy ciiRuns_iff (.obj 5) ciiW
theorem ciiRuns_wrong3 : ¬Law (CiiRuns) (fun a => (do let _ ← ciiRuns a; return .none)) := refutedBy ciiRuns_iff (.obj 5) ciiW
/-- An interpreter of another module is closed too. -/
theorem ciiClose_wrong1 : ¬Law (CiiClose) (fun a => argK "_interpreters.destroy" (fun _ => []) (ciiClose a)) := refutedBy ciiClose_iff (.obj 5) ciiW
theorem ciiClose_wrong2 : ¬Law (CiiClose) (fun a => argK "_interpreters.destroy" (fun _ => [(cs "restrict", .bool false)]) (ciiClose a)) := refutedBy ciiClose_iff (.obj 5) ciiW
theorem ciiClose_wrong3 : ¬Law (CiiClose) (fun a => sk "_interpreters.destroy" (ciiClose a)) := refutedBy ciiClose_iff (.obj 5) ciiW
theorem ciiClose_wrong4 : ¬Law (CiiClose) (fun a => passL "InterpreterError" (ciiClose a)) := refutedBy ciiClose_iff (.obj 5) (ciiW [("_interpreters.destroy", [oops "InterpreterError" ["Exception"]])])
/-- The named values are lost. -/
theorem ciiPrepare_wrong1 : ¬Law (fun a => CiiPrepare a (some (.obj 6)) [(cs "k", .int 2)]) (fun a => argK "dict" (fun _ => []) (ciiPrepare a (some (.obj 6)) [(cs "k", .int 2)])) := refutedBy ciiPrepare_iff (.obj 5) ciiW
theorem ciiPrepare_wrong2 : ¬Law (fun a => CiiPrepare a (some (.obj 6)) [(cs "k", .int 2)]) (fun a => argF "_interpreters.set___main___attrs" (fun _ => [.int 3, .obj 6]) (ciiPrepare a (some (.obj 6)) [(cs "k", .int 2)])) := refutedBy ciiPrepare_iff (.obj 5) ciiW
theorem ciiPrepare_wrong3 : ¬Law (fun a => CiiPrepare a (some (.obj 6)) [(cs "k", .int 2)]) (fun a => argK "_interpreters.set___main___attrs" (fun _ => []) (ciiPrepare a (some (.obj 6)) [(cs "k", .int 2)])) := refutedBy ciiPrepare_iff (.obj 5) ciiW
theorem ciiPrepare_wrong4 : ¬Law (fun a => CiiPrepare a (some (.obj 6)) [(cs "k", .int 2)]) (fun a => (do let _ ← ciiPrepare a (some (.obj 6)) [(cs "k", .int 2)]; return .int 3)) := refutedBy ciiPrepare_iff (.obj 5) ciiW
/-- dict(None, k=2) is asked. -/
theorem ciiPrepare_wrong5 : ¬Law (fun a => CiiPrepare a none [(cs "k", .int 2)]) (fun a => (do let _ ← fn "dict" [.none] [(cs "k", .int 2)]; let _ ← rd a "_id"; return .none)) := refutedBy ciiPrepare_iff (.obj 5) ciiW
theorem ciiPrepare_wrong6 : ¬Law (fun a => CiiPrepare a none [(cs "k", .int 2)]) (fun a => argF "_interpreters.set___main___attrs" (fun _ => [.int 3, .none]) (ciiPrepare a none [(cs "k", .int 2)])) := refutedBy ciiPrepare_iff (.obj 5) ciiW
theorem ciiExec_wrong1 : ¬Law (fun a => CiiExec a (st "x")) (fun a => argK "_interpreters.exec" (fun _ => []) (ciiExec a (st "x"))) := refutedBy ciiExec_iff (.obj 5) ciiW
theorem ciiExec_wrong2 : ¬Law (fun a => CiiExec a (st "x")) (fun a => argF "_interpreters.exec" (fun _ => [.int 3, st ""]) (ciiExec a (st "x"))) := refutedBy ciiExec_iff (.obj 5) ciiW
theorem ciiExec_wrong3 : ¬Law (fun a => CiiExec a (st "x")) (fun a => (do let _ ← ciiExec a (st "x"); return .int 3)) := refutedBy ciiExec_iff (.obj 5) ciiW
/-- The failure is lost. -/
theorem ciiExec_wrong4 : ¬Law (fun a => CiiExec a (st "x")) (fun a => passL "ExecutionFailed" (ciiExec a (st "x"))) := refutedBy ciiExec_iff (.obj 5) (ciiW [("_interpreters.exec", [o 38])])
/-- The failure is given, not raised. -/
theorem ciiExec_wrong5 : ¬Law (fun a => CiiExec a (st "x")) (fun a => (do let _ ← rd a "_id"; fn "_interpreters.exec" [.int 3, st "x"] [(cs "restrict", .bool true)])) := refutedBy ciiExec_iff (.obj 5) (ciiW [("_interpreters.exec", [o 38])])
/-- The arguments are lost. -/
theorem ciiCallee_wrong1 : ¬Law (fun a => CiiCallee a (.obj 6, V.list [.int 1], dictOf [])) (fun a => argF "_interpreters.call" (fun l => l.take 2) (ciiCallee a (.obj 6, V.list [.int 1], dictOf []))) := refutedBy ciiCallee_iff (.obj 5) ciiW
theorem ciiCallee_wrong2 : ¬Law (fun a => CiiCallee a (.obj 6, V.list [.int 1], dictOf [])) (fun a => argK "_interpreters.call" (fun _ => []) (ciiCallee a (.obj 6, V.list [.int 1], dictOf []))) := refutedBy ciiCallee_iff (.obj 5) ciiW
theorem ciiCallee_wrong3 : ¬Law (fun a => CiiCallee a (.obj 6, V.list [.int 1], dictOf [])) (fun a => (do let _ ← ciiCallee a (.obj 6, V.list [.int 1], dictOf []); return V.list [.int 7, .none])) := refutedBy ciiCallee_iff (.obj 5) ciiW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
