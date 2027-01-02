import PyLean.TextLibs.Lcl.WrongLcl

/-! Lib/_threading_local.py: wrong functions that the laws of Lcl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- All have one key. -/
theorem lclInit_wrong1 : ¬Law (LclInit) (fun a => (do let _ ← sets a "key" (st "_threading_local._localimpl."); let d ← lift (newM 0 (dictOf [])); let _ ← sets a "dicts" d; return .none)) := refutedBy lclInit_iff (.obj 5) lclW
theorem lclInit_wrong2 : ¬Law (LclInit) (fun a => (do let n ← fn "id" [a]; let t ← lift (strA n); let _ ← sets a "key" (.str (cs "_threading_local._localimpl." ++ t)); return .none)) := refutedBy lclInit_iff (.obj 5) lclW
theorem lclInit_wrong3 : ¬Law (LclInit) (fun a => (do let n ← fn "id" [a]; let _ ← sets a "key" n; let d ← lift (newM 0 (dictOf [])); let _ ← sets a "dicts" d; return .none)) := refutedBy lclInit_iff (.obj 5) lclW
/-- The reference to the thread is given. -/
theorem lclGet_wrong1 : ¬Law (LclGet) (fun a => (do let _ ← lclGet a; return .obj 31)) := refutedBy lclGet_iff (.obj 5) lclW
/-- The thread is the key, and not its id. -/
theorem lclGet_wrong2 : ¬Law (LclGet) (fun a => (do let t ← fn "current_thread" []; let d ← rd a "dicts"; let p ← lift (itemGet d t); lift (itemAt p 1))) := refutedBy lclGet_iff (.obj 5) lclW
theorem lclGet_wrong3 : ¬Law (LclGet) (fun a => (do let t ← fn "current_thread" []; let d ← rd a "dicts"; let i ← fn "id" [t]; let p ← me d "get" [i]; lift (itemAt p 1))) := refutedBy lclGet_iff (.obj 5) (lclW [("get", [.ok (V.list [.obj 31, .obj 32])])])
theorem lclLocalGone_wrong1 : ¬Law (LclLocalGone) (fun a => return .none) := refutedBy lclLocalGone_iff (.obj 5, st "k") lclAlive
theorem lclLocalGone_wrong2 : ¬Law (LclLocalGone) (fun a => lclThreadGone a) := refutedBy lclLocalGone_iff (.obj 5, st "k") lclAlive
theorem lclLocalGone_wrong3 : ¬Law (LclLocalGone) (fun a => sk "del []" (lclLocalGone a)) := refutedBy lclLocalGone_iff (.obj 5, st "k") lclAlive
/-- A thread that is gone is an error. -/
theorem lclLocalGone_wrong4 : ¬Law (LclLocalGone) (fun a => (do let t ← app a.1 []; let d ← rd t "__dict__"; let _ ← lift (itemDel d a.2); return .none)) := refutedBy lclLocalGone_iff (.obj 5, st "k") lclW
theorem lclThreadGone_wrong1 : ¬Law (LclThreadGone) (fun a => return .none) := refutedBy lclThreadGone_iff (.obj 5, .int 7) lclAlive
theorem lclThreadGone_wrong2 : ¬Law (LclThreadGone) (fun a => lclLocalGone a) := refutedBy lclThreadGone_iff (.obj 5, .int 7) lclAlive
/-- A thread that is not there is no error. -/
theorem lclThreadGone_wrong3 : ¬Law (LclThreadGone) (fun a => argM "pop" (fun l => l ++ [.none]) (lclThreadGone a)) := refutedBy lclThreadGone_iff (.obj 5, .int 7) lclAlive
theorem lclThreadGone_wrong4 : ¬Law (LclThreadGone) (fun a => (do let t ← app a.1 []; let d ← rd t "dicts"; let _ ← me d "pop" [a.2]; return .none)) := refutedBy lclThreadGone_iff (.obj 5, .int 7) lclW
/-- Nothing is kept. -/
theorem lclCreate_wrong1 : ¬Law (LclCreate) (fun a => sk "[]=" (lclCreate a)) := refutedBy lclCreate_iff (.obj 5) lclW
theorem lclCreate_wrong2 : ¬Law (LclCreate) (fun a => (do let _ ← lclCreate a; return .none)) := refutedBy lclCreate_iff (.obj 5) lclW
/-- Another dict is given. -/
theorem lclCreate_wrong3 : ¬Law (LclCreate) (fun a => (do let _ ← lclCreate a; return dictOf [])) := refutedBy lclCreate_iff (.obj 5) lclW
/-- Nothing is told when the thread ends. -/
theorem lclCreate_wrong4 : ¬Law (LclCreate) (fun a => argF "ref" (·.take 1) (lclCreate a)) := refutedBy lclCreate_iff (.obj 5) lclW
/-- Nothing is done around the body. -/
theorem lclWith_wrong1 : ¬Law (fun a : V × List V => LclWith a.1 "body" a.2) (fun a => fn "body" a.2) := refutedBy lclWith_iff (.obj 5, [.int 1]) lclW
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
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
