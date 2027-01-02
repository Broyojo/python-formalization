import PyLean.TextLibs.Ctp.WrongCtp

/-! Lib/ctypes/__init__.py: wrong functions that the laws of Ctp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ctpLook_wrong2 : ¬Law (CtpLook) (fun a => fail (builtinX "AttributeError" [] a.2)) := refutedBy ctpLook_iff (.obj 5, cs "f") ctpW
/-- A name such as __f__ is looked for in the library. -/
theorem ctpLook_wrong3 : ¬Law (CtpLook) (fun a => me a.1 "__getitem__" [.str a.2]) := refutedBy ctpLook_iff (.obj 5, cs "__f__") ctpW
/-- "__" alone is looked for. -/
theorem ctpLook_wrong4 : ¬Law (CtpLook) (fun a => me a.1 "__getitem__" [.str a.2]) := refutedBy ctpLook_iff (.obj 5, cs "__") ctpW
/-- The function does not know its name. -/
theorem ctpItem_wrong1 : ¬Law (CtpItem) (fun a => ns "__name__" (ctpItem a)) := refutedBy ctpItem_iff (.obj 5, st "f") ctpW
/-- Two arguments and no tuple -/
theorem ctpItem_wrong2 : ¬Law (CtpItem) (fun a => (do let f ← me a.1 "_FuncPtr" [a.2, a.1]; let _ ← sets f "__name__" a.2; return f)) := refutedBy ctpItem_iff (.obj 5, st "f") ctpW
/-- An ordinal becomes the name. -/
theorem ctpItem_wrong3 : ¬Law (CtpItem) (fun a => (do let f ← me a.1 "_FuncPtr" [V.list [a.2, a.1]]; let _ ← sets f "__name__" a.2; return f)) := refutedBy ctpItem_iff (.obj 5, .int 3) ctpW
theorem ctpLoader_wrong1 : ¬Law (CtpLoader) (fun a => return .none) := refutedBy ctpLoader_iff (.obj 5, .obj 6) ctpW
theorem ctpLoader_wrong2 : ¬Law (CtpLoader) (fun a => ctpLoader (a.1, a.1)) := refutedBy ctpLoader_iff (.obj 5, .obj 6) ctpW
theorem ctpLoader_wrong3 : ¬Law (CtpLoader) (fun a => (do let _ ← sets a.1 "_dlltype" a.2; return a.1)) := refutedBy ctpLoader_iff (.obj 5, .obj 6) ctpW
/-- The library is loaded again each time. -/
theorem ctpFind_wrong1 : ¬Law (CtpFind) (fun a => me a.1 "_dlltype" [.str a.2]) := refutedBy ctpFind_iff (.obj 5, cs "n") ctpW
/-- An OSError comes out. -/
theorem ctpFind_wrong2 : ¬Law (CtpFind) (fun a => (do let d ← me a.1 "_dlltype" [.str a.2]; let _ ← fn "setattr" [a.1, .str a.2, d]; return d)) := refutedBy ctpFind_iff (.obj 5, cs "n") (ctpW [] [("_dlltype", [oops "OSError"])])
/-- A name with a '_' at its beginning is loaded. -/
theorem ctpFind_wrong3 : ¬Law (CtpFind) (fun a => (do let d ← me a.1 "_dlltype" [.str a.2]; let _ ← fn "setattr" [a.1, .str a.2, d]; return d)) := refutedBy ctpFind_iff (.obj 5, cs "_n") ctpW
/-- The empty name is an AttributeError. -/
theorem ctpFind_wrong4 : ¬Law (CtpFind) (fun a => fail (builtinX "AttributeError" [] a.2)) := refutedBy ctpFind_iff (.obj 5, []) ctpW
/-- A library that is loaded is loaded again. -/
theorem ctpEntry_wrong1 : ¬Law (CtpEntry ctpKinds) (fun a => me a.1 "_dlltype" [a.2]) := refutedBy ctpEntry_iff (.obj 5, st "n") ctpW
theorem ctpEntry_wrong2 : ¬Law (CtpEntry ctpKinds) (fun a => me a.1 "__getattr__" [a.2]) := refutedBy ctpEntry_iff (.obj 5, st "n") ctpW
theorem ctpEntry_wrong3 : ¬Law (CtpEntry ctpKinds) (fun a => return .none) := refutedBy ctpEntry_iff (.obj 5, st "n") ctpW
/-- getattr(self, str(name)) -/
theorem ctpEntry_wrong4 : ¬Law (CtpEntry ctpKinds) (fun a => (do let t ← lift (strA a.2); fn "getattr" [a.1, .str t])) := refutedBy ctpEntry_iff (.obj 5, .int 5) ctpW
/-- getattr(self, os.fspath(name)) -/
theorem ctpEntry_wrong5 : ¬Law (CtpEntry ctpKinds) (fun a => (do let t ← fn "_os.fspath" [a.2]; fn "getattr" [a.1, t])) := refutedBy ctpEntry_iff (.obj 5, .obj 9) ctpW
/-- cdll[None] is the program itself, as CDLL(None) is. -/
theorem ctpEntry_wrong6 : ¬Law (CtpEntry ctpKinds) (fun a => (if a.2 = .none then me a.1 "_dlltype" [a.2] else (ctpEntry ctpKinds a))) := refutedBy ctpEntry_iff (.obj 5, .none) ctpW
/-- The text names another kind. -/
theorem ctpEntry_wrong7 : ¬Law (CtpEntry ctpKinds) (fun a => fail (typeX (cs "attribute name must be string, not 'str'"))) := refutedBy ctpEntry_iff (.obj 5, rawV "bytes" (cs "x")) ctpW
/-- A library that is loaded is taken again. -/
theorem ctpOpen_wrong1 : ¬Law (CtpOpen) (fun a => fn "getattr" [a.1, a.2]) := refutedBy ctpOpen_iff (.obj 5, st "n") ctpW
/-- The library is kept. -/
theorem ctpOpen_wrong2 : ¬Law (CtpOpen) (fun a => (do let d ← me a.1 "_dlltype" [a.2]; let _ ← fn "setattr" [a.1, a.2, d]; return d)) := refutedBy ctpOpen_iff (.obj 5, st "n") ctpW
theorem ctpOpen_wrong3 : ¬Law (CtpOpen) (fun a => me a.1 "_dlltype" []) := refutedBy ctpOpen_iff (.obj 5, st "n") ctpW
/-- The object is given once. -/
theorem ctpCast_wrong1 : ¬Law (CtpCast) (fun a => fn "_cast" [a.1, a.2]) := refutedBy ctpCast_iff (.obj 5, .obj 6) ctpW
theorem ctpCast_wrong2 : ¬Law (CtpCast) (fun a => fn "_cast" [a.1, a.2, a.2]) := refutedBy ctpCast_iff (.obj 5, .obj 6) ctpW
theorem ctpCast_wrong3 : ¬Law (CtpCast) (fun a => fn "_cast" [a.1, a.1, a.1]) := refutedBy ctpCast_iff (.obj 5, .obj 6) ctpW
/-- The default is 0. -/
theorem ctpString_wrong1 : ¬Law (CtpString) (fun a => ctpString (a.1, some (.int 0))) := refutedBy ctpString_iff (.obj 5, none) ctpW
/-- size is not handed on. -/
theorem ctpString_wrong2 : ¬Law (CtpString) (fun a => ctpString (a.1, none)) := refutedBy ctpString_iff (.obj 5, some (.int 3)) ctpW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
