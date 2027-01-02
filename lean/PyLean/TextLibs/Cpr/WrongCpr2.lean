import PyLean.TextLibs.Cpr.WrongCpr

/-! Lib/copyreg.py: wrong functions that the laws of Cpr/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cprReduce_wrong4 : ¬Law (CprReduce) (fun a => andV .none (cprReduce a)) := refutedBy cprReduce_iff (.obj 1, .int 1) crgNo
theorem cprReduce_wrong5 : ¬Law (CprReduce) (fun a => passL "AttributeError" (cprReduce a)) := refutedBy cprReduce_iff (.obj 1, .int 1) (crgW [] [("__mro__", oops "AttributeError")])
theorem cprNew_wrong1 : ¬Law ((fun a : V × List V => CprNew a.1 a.2)) (fun a => cprNew a.1 []) := refutedBy cprNew_iff (.obj 5, [.int 1, .int 2]) crgW
/-- The class is not given to __new__(). -/
theorem cprNew_wrong2 : ¬Law ((fun a : V × List V => CprNew a.1 a.2)) (fun a => argM "__new__" (·.drop 1) (cprNew a.1 a.2)) := refutedBy cprNew_iff (.obj 5, [.int 1, .int 2]) crgW
theorem cprNew_wrong3 : ¬Law ((fun a : V × List V => CprNew a.1 a.2)) (fun a => cprNew a.1 a.2.reverse) := refutedBy cprNew_iff (.obj 5, [.int 1, .int 2]) crgW
/-- The keywords are left out. -/
theorem cprNewEx_wrong1 : ¬Law ((fun a : V × V × V => CprNewEx a.1 a.2.1 a.2.2)) (fun a => cprNewEx a.1 a.2.1 (dictOf [])) := refutedBy cprNewEx_iff (.obj 5, V.list [.int 1], dictOf [(st "k", .int 2)]) crgW
theorem cprNewEx_wrong2 : ¬Law ((fun a : V × V × V => CprNewEx a.1 a.2.1 a.2.2)) (fun a => cprNewEx a.1 (V.list []) a.2.2) := refutedBy cprNewEx_iff (.obj 5, V.list [.int 1], dictOf [(st "k", .int 2)]) crgW
theorem cprNewEx_wrong3 : ¬Law ((fun a : V × V × V => CprNewEx a.1 a.2.1 a.2.2)) (fun a => argM "__new__" (·.drop 1) (cprNewEx a.1 a.2.1 a.2.2)) := refutedBy cprNewEx_iff (.obj 5, V.list [.int 1], dictOf [(st "k", .int 2)]) crgW
/-- The names are not kept. -/
theorem cprSlotNames_wrong1 : ¬Law (CprSlotNames) (fun a => ns "__slotnames__" (cprSlotNames a)) := refutedBy cprSlotNames_iff (.obj 5) (crgW [("in", [yes])])
theorem cprSlotNames_wrong2 : ¬Law (CprSlotNames) (fun a => (do let _ ← cprSlotNames a; return .none)) := refutedBy cprSlotNames_iff (.obj 5) (crgW [("in", [yes])])
theorem cprSlotNames_wrong3 : ¬Law (CprSlotNames) (fun a => (do let _ ← rd a "__dict__"; cprSlotNames a)) := refutedBy cprSlotNames_iff (.obj 5) (crgW [("in", [yes])])
/-- A list that is kept is not used. -/
theorem cprSlotNames_wrong4 : ¬Law (CprSlotNames) (fun a => andV .none (cprSlotNames a)) := refutedBy cprSlotNames_iff (.obj 5) (crgW [("get", [o 60])])
theorem cprSlotNames_wrong5 : ¬Law (CprSlotNames) (fun a => passL "AttributeError" (cprSlotNames a)) := refutedBy cprSlotNames_iff (.obj 5) (crgW [] [("__dict__", oops "AttributeError")])
/-- A code of 0 is taken. -/
theorem cprAdd_wrong1 : ¬Law (CprAdd) (fun a => cprAdd (a.1, a.2.1, .int 5)) := refutedBy cprAdd_iff (st "m", st "n", .int 0) crgW
/-- The name comes before the module. -/
theorem cprAdd_wrong2 : ¬Law (CprAdd) (fun a => cprAdd (a.2.1, a.1, a.2.2)) := refutedBy cprAdd_iff (crgK) crgW
/-- The same code for the same name again is refused. -/
theorem cprAdd_wrong3 : ¬Law (CprAdd) (fun a => cprPut (V.list [a.1, a.2.1]) a.2.2) := refutedBy cprAdd_iff (crgK) crgHas
/-- A name that has another code is no matter. -/
theorem cprAdd_wrong4 : ¬Law (CprAdd) (fun a => return .none) := refutedBy cprAdd_iff (crgK) (crgW [("in", [yes])])
theorem cprRemove_wrong1 : ¬Law (CprRemove) (fun a => cprRemove (a.2.1, a.1, a.2.2)) := refutedBy cprRemove_iff (crgK) crgHas
theorem cprRemove_wrong2 : ¬Law (CprRemove) (fun a => cprWrong (V.list [a.1, a.2.1]) a.2.2) := refutedBy cprRemove_iff (crgK) crgHas
/-- Nothing is removed. -/
theorem cprRemove_wrong3 : ¬Law (CprRemove) (fun a => return .none) := refutedBy cprRemove_iff (crgK) crgHas
/-- A name without this code is no matter. -/
theorem cprRemove_wrong4 : ¬Law (CprRemove) (fun a => return .none) := refutedBy cprRemove_iff (crgK) crgW
theorem cprClear_wrong1 : ¬Law (CprClear) (fun a => return .none) := refutedBy cprClear_iff () crgW
theorem cprClear_wrong2 : ¬Law (CprClear) (fun a => sk "clear" (cprClear a)) := refutedBy cprClear_iff () crgW
/-- The codes are forgotten. -/
theorem cprClear_wrong3 : ¬Law (CprClear) (fun a => (do let _ ← me cprRegistry "clear"; return .none)) := refutedBy cprClear_iff () crgW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
