import PyLean.TextLibs.Lcl.WrongLcl

/-! Lib/_threading_local.py: wrong functions that the laws of Lcl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The lock stays taken. -/
theorem lclWith_wrong2 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => sk "with end" (lclWith a.1 "body" a.2)) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclW
/-- The dict of the thread that came last is used. -/
theorem lclWith_wrong3 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => sk "object.__setattr__" (lclWith a.1 "body" a.2)) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclW
theorem lclWith_wrong4 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => lclWith a.1 "body" []) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclW
theorem lclWith_wrong5 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => (do let _ ← lclWith a.1 "body" a.2; return .none)) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclW
/-- __init__() is not called for a new thread. -/
theorem lclWith_wrong6 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => sk "" (lclWith a.1 "body" a.2)) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclNone
/-- The keywords are lost. -/
theorem lclWith_wrong7 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => argK "" (fun k => k.drop 1) (lclWith a.1 "body" a.2)) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclNone
/-- A new thread is an error. -/
theorem lclWith_wrong8 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => (do let _ ← fn "object.__getattribute__" [a.1, st "_local__impl"]; let _ ← me (.obj 36) "get_dict" []; fail (builtinX "KeyError" ["LookupError"] (cs "x")))) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclNone
/-- A StopIteration goes on as it is. -/
theorem lclWith_wrong9 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => (do let _ ← fn "object.__getattribute__" [a.1, st "_local__impl"]; let _ ← me (.obj 36) "get_dict" []; fail (builtinX "StopIteration" [] (cs "x")))) := refutedBy lclWith_iff (.obj 5, [.int 1]) (lclW [("get_dict", [oops "StopIteration"])])
theorem lclNew_wrong1 : ¬Law (LclNew) (fun a => lclNew { a with args := [] }) := refutedBy lclNew_iff (⟨.obj 5, [.int 1], [(cs "q", .int 2)]⟩) lclW
theorem lclNew_wrong2 : ¬Law (LclNew) (fun a => lclNew { a with kw := [] }) := refutedBy lclNew_iff (⟨.obj 5, [.int 1], [(cs "q", .int 2)]⟩) lclW
/-- __init__() is called twice in the first thread. -/
theorem lclNew_wrong3 : ¬Law (LclNew) (fun a => sk "create_dict" (lclNew a)) := refutedBy lclNew_iff (⟨.obj 5, [.int 1], [(cs "q", .int 2)]⟩) lclW
/-- Arguments that nobody takes are allowed. -/
theorem lclNew_wrong4 : ¬Law (LclNew) (fun a => lclNew { a with args := [] }) := refutedBy lclNew_iff ⟨.obj 5, [.int 1], []⟩ (lclW [] [("__init__", .ok (cls "object.__init__"))])
theorem lclNew_wrong5 : ¬Law (LclNew) (fun a => fail (typeX (cs "Initialization arguments are not supported"))) := refutedBy lclNew_iff ⟨.obj 5, [], []⟩ lclW
theorem lclNew_wrong6 : ¬Law (LclNew) (fun a => fail (typeX (cs "local() takes no arguments"))) := refutedBy lclNew_iff ⟨.obj 5, [.int 1], []⟩ (lclW [] [("__init__", .ok (cls "object.__init__"))])
theorem lclRead_wrong1 : ¬Law (LclRead) (fun a => fn "object.__getattribute__" [a.1, a.2]) := refutedBy lclRead_iff (.obj 5, st "x") lclW
theorem lclRead_wrong2 : ¬Law (LclRead) (fun a => lclRead (a.1, st "__dict__")) := refutedBy lclRead_iff (.obj 5, st "x") lclW
theorem lclRead_wrong3 : ¬Law (LclRead) (fun a => lclDelete a) := refutedBy lclRead_iff (.obj 5, st "x") lclW
theorem lclWrite_wrong1 : ¬Law (LclWrite) (fun a => fn "object.__setattr__" [a.1, a.2.1, a.2.2]) := refutedBy lclWrite_iff (.obj 5, st "x", .int 1) lclW
theorem lclWrite_wrong2 : ¬Law (LclWrite) (fun a => lclWrite (a.1, a.2.1, .none)) := refutedBy lclWrite_iff (.obj 5, st "x", .int 1) lclW
theorem lclWrite_wrong3 : ¬Law (LclWrite) (fun a => lclDelete (a.1, a.2.1)) := refutedBy lclWrite_iff (.obj 5, st "x", .int 1) lclW
/-- __dict__ can be set. -/
theorem lclWrite_wrong4 : ¬Law (LclWrite) (fun a => lclWith a.1 "object.__setattr__" [a.1, a.2.1, a.2.2]) := refutedBy lclWrite_iff (.obj 5, st "__dict__", .int 1) lclW
theorem lclWrite_wrong5 : ¬Law (LclWrite) (fun a => fail (builtinX "AttributeError" [] (cs "local object attribute '__dict__' is read-only"))) := refutedBy lclWrite_iff (.obj 5, st "__dict__", .int 1) lclW
theorem lclDelete_wrong1 : ¬Law (LclDelete) (fun a => fn "object.__delattr__" [a.1, a.2]) := refutedBy lclDelete_iff (.obj 5, st "x") lclW
/-- The attribute is set to None. -/
theorem lclDelete_wrong2 : ¬Law (LclDelete) (fun a => lclWrite (a.1, a.2, .none)) := refutedBy lclDelete_iff (.obj 5, st "x") lclW
theorem lclDelete_wrong3 : ¬Law (LclDelete) (fun a => lclWith a.1 "object.__delattr__" [a.1, a.2]) := refutedBy lclDelete_iff (.obj 5, st "__dict__") lclW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
