import PyLean.TextLibs.Cip.WrongCip

/-! Lib/concurrent/interpreters/_crossinterp.py: wrong functions that the laws of Cip/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cipInit_wrong1 : ¬Law (CipInit (.obj 5)) (fun a => ns "getter" (cipInit (.obj 5) a)) := refutedBy cipInit_iff (.obj 6) cipW
/-- The name is not there. -/
theorem cipInit_wrong2 : ¬Law (CipInit (.obj 5)) (fun a => ns "name" (cipInit (.obj 5) a)) := refutedBy cipInit_iff (.obj 6) cipW
theorem cipInit_wrong3 : ¬Law (CipInit (.obj 5)) (fun a => argF "classmethod" (fun _ => [.obj 5]) (cipInit (.obj 5) a)) := refutedBy cipInit_iff (.obj 6) cipW
theorem cipInit_wrong4 : ¬Law (CipInit (.obj 5)) (fun a => (do let _ ← cipInit (.obj 5) a; return a)) := refutedBy cipInit_iff (.obj 6) cipW
/-- A second name takes the place of the first. -/
theorem cipName_wrong1 : ¬Law (fun a => CipName a (st "x")) (fun a => (do let _ ← rd a "name"; let _ ← sets a "name" (st "x"); return .none)) := refutedBy cipName_iff (.obj 5) cipW
theorem cipName_wrong2 : ¬Law (fun a => CipName a (st "x")) (fun a => ns "name" (cipName a (st "x"))) := refutedBy cipName_iff (.obj 5) (cipW [] [("name", .ok .none)])
/-- A second name is left out silently. -/
theorem cipName_wrong3 : ¬Law (fun a => CipName a (st "x")) (fun a => (do let _ ← rd a "name"; return .none)) := refutedBy cipName_iff (.obj 5) cipW
theorem cipGet_wrong1 : ¬Law (fun a => CipGet a (.obj 7)) (fun a => argM "getter" (fun _ => [.obj 7, .none]) (cipGet a (.obj 7))) := refutedBy cipGet_iff ((.obj 5, .none)) cipW
theorem cipGet_wrong2 : ¬Law (fun a => CipGet a (.obj 7)) (fun a => rd a.1 "getter") := refutedBy cipGet_iff ((.obj 5, .none)) cipW
/-- The method is there for an instance too. -/
theorem cipGet_wrong3 : ¬Law (fun a => CipGet a (.obj 7)) (fun a => cipGet (a.1, .none) (.obj 7)) := refutedBy cipGet_iff (.obj 5, .obj 8) cipW
theorem cipGet_wrong4 : ¬Law (fun a => CipGet a (.obj 7)) (fun a => (do let _ ← cipGet a (.obj 7); return .none)) := refutedBy cipGet_iff ((.obj 5, .none)) cipW
/-- Another default of name -/
theorem cipMake_wrong1 : ¬Law (fun a => CipMake kindName a (st "queue") (st "m") none) (fun a => cipMake kindName a (st "queue") (st "m") (some (st "UNBOUND_ITEM"))) := refutedBy cipMake_iff (.obj 5) cipW
theorem cipMake_wrong2 : ¬Law (fun a => CipMake kindName a (st "queue") (st "m") none) (fun a => cipMake kindName a (st "channel") (st "m") none) := refutedBy cipMake_iff (.obj 5) cipW
/-- The module and the name are exchanged. -/
theorem cipMake_wrong3 : ¬Law (fun a => CipMake kindName a (st "queue") (st "m") none) (fun a => cipMake kindName a (st "queue") (st "UNBOUND") (some (st "m"))) := refutedBy cipMake_iff (.obj 5) cipW
/-- There is no class of its own. -/
theorem cipMake_wrong4 : ¬Law (fun a => CipMake kindName a (st "queue") (st "m") none) (fun a => fn "object.__new__" [a]) := refutedBy cipMake_iff (.obj 5) cipW
theorem cipMake_wrong5 : ¬Law (fun a => CipMake kindName a (st "queue") (st "m") none) (fun a => (do let _ ← cipMake kindName a (st "queue") (st "m") none; fn "type" [st "UnboundqueueItem"])) := refutedBy cipMake_iff (.obj 5) cipW
/-- The name of the type is not cut. -/
theorem cipMake_wrong6 : ¬Law (fun a => CipMake (fun _ => List.replicate 60 76) a (.obj 6) (st "m") none) (fun a => (do let _ ← rd a "__doc__"; fail (typeX (cs "replace() argument 2 must be str, not " ++ List.replicate 60 76)))) := refutedBy cipMake_iff (.obj 5) cipW
/-- A class without a doc asks for a str too. -/
theorem cipMake_wrong7 : ¬Law (fun a => CipMake (fun _ => List.replicate 60 76) a (.obj 6) (st "m") none) (fun a => (do let _ ← rd a "__doc__"; fail (typeX (cs "replace() argument 2 must be str, not " ++ List.replicate 50 76)))) := refutedBy cipMake_iff (.obj 5) (cipW [] [("__doc__", .ok .none)])
theorem cipNew_wrong1 : ¬Law (CipNew) (fun a => (do let _ ← fn "object.__new__" [a]; return .obj 23)) := refutedBy cipNew_iff (.obj 5) cipW
/-- The module and the name are exchanged. -/
theorem cipNew_wrong2 : ¬Law (CipNew) (fun a => (do let _ ← cipPath a; fail (builtinX "Exception" [] (cs "use N.m")))) := refutedBy cipNew_iff (.obj 5) cipW
theorem cipNew_wrong3 : ¬Law (CipNew) (fun a => (do let _ ← cipPath a; fail (typeX (cs "use m.N")))) := refutedBy cipNew_iff (.obj 5) cipW
theorem cipShow_wrong1 : ¬Law (CipShow) (fun a => (do let _ ← cipPath a; return st "N.m")) := refutedBy cipShow_iff (.obj 5) cipW
theorem cipShow_wrong2 : ¬Law (CipShow) (fun a => rd a "_NAME") := refutedBy cipShow_iff (.obj 5) cipW
theorem cipShow_wrong3 : ¬Law (CipShow) (fun a => (do let _ ← cipPath a; return st "<m.N>")) := refutedBy cipShow_iff (.obj 5) cipW
/-- The number without a tuple -/
theorem cipFlag_wrong1 : ¬Law (CipFlag) (fun a => return .int 3) := refutedBy cipFlag_iff (cls "UNBOUND") cipW
theorem cipFlag_wrong2 : ¬Law (CipFlag) (fun a => return V.list [.int 1]) := refutedBy cipFlag_iff (cls "UNBOUND") cipW
/-- Two flags are exchanged. -/
theorem cipFlag_wrong3 : ¬Law (CipFlag) (fun a => return V.list [.int 2]) := refutedBy cipFlag_iff (cls "UNBOUND_REMOVE") cipW
/-- None is taken as UNBOUND. -/
theorem cipFlag_wrong4 : ¬Law (CipFlag) (fun a => return V.list [.int 3]) := refutedBy cipFlag_iff .none cipW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
