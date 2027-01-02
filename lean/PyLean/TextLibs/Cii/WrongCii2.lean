import PyLean.TextLibs.Cii.WrongCii

/-! Lib/concurrent/interpreters/__init__.py: wrong functions that the laws of Cii/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ciiNew_wrong3 : ¬Law (CiiNew) (fun a => ns "_id" (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
theorem ciiNew_wrong4 : ¬Law (CiiNew) (fun a => ns "_whence" (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
theorem ciiNew_wrong5 : ¬Law (CiiNew) (fun a => ns "_ownsref" (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
/-- It is not known afterwards. -/
theorem ciiNew_wrong6 : ¬Law (CiiNew) (fun a => sk "_known.__setitem__" (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
/-- It is not counted. -/
theorem ciiNew_wrong7 : ¬Law (CiiNew) (fun a => sk "_interpreters.incref" (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, some (.int 5), none⟩ ciiGone
theorem ciiNew_wrong8 : ¬Law (CiiNew) (fun a => argF "super().__new__" (fun _ => [.obj 6]) (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiGone
/-- A second object is made for the same id. -/
theorem ciiNew_wrong9 : ¬Law (CiiNew) (fun a => return .obj 34) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ ciiW
/-- A str is taken for an id. -/
theorem ciiNew_wrong10 : ¬Law (CiiNew) (fun a => return .obj 34) := refutedBy ciiNew_iff ⟨.obj 5, st "3", none, none⟩ ciiGone
theorem ciiNew_wrong11 : ¬Law (CiiNew) (fun a => fail (typeX (cs "id must be an int, got str"))) := refutedBy ciiNew_iff ⟨.obj 5, st "3", none, none⟩ ciiGone
/-- An unknown origin is taken. -/
theorem ciiNew_wrong12 : ¬Law (CiiNew) (fun a => return .obj 34) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, some (.int 6), none⟩ ciiGone
theorem ciiNew_wrong13 : ¬Law (CiiNew) (fun a => fail (builtinX "AssertionError" [] [])) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, some (.int 6), none⟩ ciiGone
/-- A known object is not checked. -/
theorem ciiNew_wrong14 : ¬Law (CiiNew) (fun a => passL "AssertionError" (ciiNew a)) := refutedBy ciiNew_iff ⟨.obj 5, .int 3, none, none⟩ (ciiW [] [("_ownsref", oops "AttributeError" ["Exception"])])
/-- The name of a subclass is not used. -/
theorem ciiRepr_wrong1 : ¬Law (CiiRepr) (fun a => (do let _ ← ciiRepr a; return st "Interpreter(3)")) := refutedBy ciiRepr_iff (.obj 5) ciiW
theorem ciiRepr_wrong2 : ¬Law (CiiRepr) (fun a => (do let _ ← ciiRepr a; return st "E(id=3)")) := refutedBy ciiRepr_iff (.obj 5) ciiW
theorem ciiRepr_wrong3 : ¬Law (CiiRepr) (fun a => (do let _ ← ciiRepr a; return st "<E 3>")) := refutedBy ciiRepr_iff (.obj 5) ciiW
/-- An int is its own hash. -/
theorem ciiHash_wrong1 : ¬Law (CiiHash) (fun a => (do let _ ← ciiHash a; return .int (2 ^ 61 - 1))) := refutedBy ciiHash_iff (.obj 5) (ciiW [] [("_id", .ok (.int (2 ^ 61 - 1)))])
theorem ciiHash_wrong2 : ¬Law (CiiHash) (fun a => (do let _ ← ciiHash a; return .int (-1))) := refutedBy ciiHash_iff (.obj 5) (ciiW [] [("_id", .ok (.int (-1)))])
theorem ciiHash_wrong3 : ¬Law (CiiHash) (fun a => (do let _ ← ciiHash a; return .int 5)) := refutedBy ciiHash_iff (.obj 5) ciiW
theorem ciiDel_wrong1 : ¬Law (CiiDel) (fun a => sk "_decref" (ciiDel a)) := refutedBy ciiDel_iff (.obj 5) ciiW
theorem ciiDel_wrong2 : ¬Law (CiiDel) (fun a => passL "ValueError" (ciiDel a)) := refutedBy ciiDel_iff (.obj 5) (ciiW [("_decref", [oops "ValueError" ["Exception"]])])
/-- It is counted down without a look at _ownsref. -/
theorem ciiDel_wrong3 : ¬Law (CiiDel) (fun a => (do let _ ← fn "_interpreters.decref" [.int 3]; return .none)) := refutedBy ciiDel_iff (.obj 5) ciiW
theorem ciiReduce_wrong1 : ¬Law (CiiReduce) (fun a => (do let _ ← ciiReduce a; return V.list [.obj 35, .int 3])) := refutedBy ciiReduce_iff (.obj 5) ciiW
/-- The class of a subclass is lost. -/
theorem ciiReduce_wrong2 : ¬Law (CiiReduce) (fun a => (do let _ ← ciiReduce a; return V.list [cls "Interpreter", V.list [.int 3]])) := refutedBy ciiReduce_iff (.obj 5) ciiW
theorem ciiReduce_wrong3 : ¬Law (CiiReduce) (fun a => (do let _ ← ciiReduce a; return V.list [.obj 35, V.list [.int 3, .int 5]])) := refutedBy ciiReduce_iff (.obj 5) ciiW
/-- A second call counts down once more. -/
theorem ciiDecref_wrong1 : ¬Law (fun a => CiiDecref a {}) (fun a => ns "_ownsref" (ciiDecref a {})) := refutedBy ciiDecref_iff (.obj 5) ciiW
theorem ciiDecref_wrong2 : ¬Law (fun a => CiiDecref a {}) (fun a => sk "_interpreters.decref" (ciiDecref a {})) := refutedBy ciiDecref_iff (.obj 5) ciiW
theorem ciiDecref_wrong3 : ¬Law (fun a => CiiDecref a {}) (fun a => (do let _ ← rd a "_ownsref"; let _ ← sets a "_ownsref" (.bool false); let _ ← rd a "_id"; let _ ← fn "_interpreters.decref" [.int 3]; return .none)) := refutedBy ciiDecref_iff (.obj 5) (ciiW [] [("_ownsref", .ok (.bool false))])
/-- An interpreter that is gone is an error. -/
theorem ciiDecref_wrong4 : ¬Law (fun a => CiiDecref a {}) (fun a => (do let b ← flagL a "_ownsref"; let _ ← sets a "_ownsref" (.bool false); let i ← rd a "_id"; let _ ← fn "_interpreters.decref" [i]; return .none)) := refutedBy ciiDecref_iff (.obj 5) (ciiW [("_interpreters.decref", [ciiLost])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
