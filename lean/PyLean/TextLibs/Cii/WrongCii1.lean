import PyLean.TextLibs.Cii.WrongCii

/-! Lib/concurrent/interpreters/__init__.py: wrong functions that the laws of Cii/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The information is not kept. -/
theorem ciiFail_wrong1 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => ns "excinfo" (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) ciiBare
theorem ciiFail_wrong2 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => sk "super().__init__" (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) ciiBare
/-- The name of the class is lost. -/
theorem ciiFail_wrong3 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => argF "super().__init__" (fun _ => [st "m"]) (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) ciiBare
theorem ciiFail_wrong4 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => argF "super().__init__" (fun _ => [st "E"]) (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) ciiBare
theorem ciiFail_wrong5 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => argF "super().__init__" (fun _ => [st ""]) (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) ciiBare
/-- A class without a message has a colon too. -/
theorem ciiFail_wrong6 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => argF "super().__init__" (fun _ => [st "E: "]) (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) (ciiBare (o 20) (.ok (st "")))
/-- The formatted text is not used. -/
theorem ciiFail_wrong7 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => argF "super().__init__" (fun _ => [st "E: m"]) (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) ciiW
/-- Without a message the name is lost. -/
theorem ciiFail_wrong8 : ¬Law (fun a => CiiFail a (.obj 6)) (fun a => argF "super().__init__" (fun _ => [st ""]) (ciiFail a (.obj 6))) := refutedBy ciiFail_iff (.obj 5) (ciiBare (o 20) (.ok (st "")))
/-- Only the message is given. -/
theorem ciiStr_wrong1 : ¬Law (CiiStr) (fun a => (do let _ ← ciiStr a; return st "S")) := refutedBy ciiStr_iff (.obj 5) ciiW
theorem ciiStr_wrong2 : ¬Law (CiiStr) (fun a => (do let _ ← ciiStr a; return st "T\n\nUncaught in the interpreter:\n\nS")) := refutedBy ciiStr_iff (.obj 5) ciiW
theorem ciiStr_wrong3 : ¬Law (CiiStr) (fun a => passL "AttributeError" (ciiStr a)) := refutedBy ciiStr_iff (.obj 5) (ciiW [("super().__str__", [oops "AttributeError" ["Exception"]])] [("errdisplay", oops "AttributeError" ["Exception"])])
/-- Without a display there is no text. -/
theorem ciiStr_wrong4 : ¬Law (CiiStr) (fun a => (do let _ ← rd a "excinfo"; let _ ← rd (.obj 21) "errdisplay"; return .none)) := refutedBy ciiStr_iff (.obj 5) (ciiW [] [("errdisplay", oops "AttributeError" ["Exception"])])
/-- The number of references is not asked for. -/
theorem ciiCreate_wrong1 : ¬Law (CiiCreate) (fun a => (do let i ← fn "_interpreters.create" []; fn "Interpreter" [i] [(cs "_ownsref", .bool true)])) := refutedBy ciiCreate_iff () ciiW
/-- The new interpreter is not counted as one of this module. -/
theorem ciiCreate_wrong2 : ¬Law (CiiCreate) (fun a => argK "Interpreter" (fun _ => []) (ciiCreate a)) := refutedBy ciiCreate_iff () ciiW
theorem ciiCreate_wrong3 : ¬Law (CiiCreate) (fun a => (do let _ ← ciiCreate a; return .none)) := refutedBy ciiCreate_iff () ciiW
/-- The order is turned round. -/
theorem ciiList_wrong1 : ¬Law (CiiList) (fun a => (do let _ ← ciiList a; lift (newOf [.obj 31, .obj 30]))) := refutedBy ciiList_iff () ciiW
/-- What is known about the origin is lost. -/
theorem ciiList_wrong2 : ¬Law (CiiList) (fun a => argK "Interpreter" (fun _ => []) (ciiList a)) := refutedBy ciiList_iff () ciiW
theorem ciiList_wrong3 : ¬Law (CiiList) (fun a => passL "ValueError" (ciiList a)) := refutedBy ciiList_iff () (ciiW [("Interpreter", [oops "ValueError" ["Exception"]])])
/-- One that is gone ends the list. -/
theorem ciiList_wrong4 : ¬Law (CiiList) (fun a => (do let _ ← ciiList a; lift (newOf []))) := refutedBy ciiList_iff () (ciiW [("Interpreter", [ciiLost, o 31])])
/-- One that is gone is an error. -/
theorem ciiList_wrong5 : ¬Law (CiiList) (fun a => (do let p ← fn "_interpreters.list_all" [] [(cs "require_ready", .bool true)]; let _ ← fn "Interpreter" [.int 0] [(cs "_whence", .int 1)]; fail (builtinX "InterpreterNotFoundError" ["InterpreterError", "Exception"] (cs "x")))) := refutedBy ciiList_iff () (ciiW [("Interpreter", [ciiLost, o 31])])
theorem ciiNow_wrong1 : ¬Law (CiiNow) (fun a => argK "Interpreter" (fun _ => []) (ciiNow a)) := refutedBy ciiNow_iff () ciiW
/-- The origin is taken for the id. -/
theorem ciiNow_wrong2 : ¬Law (CiiNow) (fun a => argF "Interpreter" (fun _ => [.int 5]) (ciiNow a)) := refutedBy ciiNow_iff () ciiW
theorem ciiNow_wrong3 : ¬Law (CiiNow) (fun a => (do let _ ← ciiNow a; return .none)) := refutedBy ciiNow_iff () ciiW
/-- The origin is not checked. -/
theorem ciiMain_wrong1 : ¬Law (CiiMain) (fun a => (do let _ ← fn "_interpreters.get_main" []; fn "Interpreter" [.int 0] [(cs "_whence", .int 1)])) := refutedBy ciiMain_iff () (ciiW [("_interpreters.get_main", [.ok (V.list [.int 0, .int 5])])])
/-- The AssertionError has no text. -/
theorem ciiMain_wrong2 : ¬Law (CiiMain) (fun a => (do let _ ← fn "_interpreters.get_main" []; fail (builtinX "AssertionError" [] []))) := refutedBy ciiMain_iff () (ciiW [("_interpreters.get_main", [.ok (V.list [.int 0, .int 5])])])
theorem ciiMain_wrong3 : ¬Law (CiiMain) (fun a => argK "Interpreter" (fun _ => []) (ciiMain a)) := refutedBy ciiMain_iff () ciiW
/-- Each interpreter is counted. -/
theorem ciiNew_wrong1 : ¬Law (CiiNew) (fun a => ciiNew { a with own := some (.bool true) }) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
/-- Each one is from this module. -/
theorem ciiNew_wrong2 : ¬Law (CiiNew) (fun a => ciiNew { a with whence := some (.int 5) }) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
