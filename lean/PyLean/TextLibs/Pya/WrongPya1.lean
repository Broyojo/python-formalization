import PyLean.TextLibs.Pya.WrongPya

/-! Lib/_py_abc.py: wrong functions that the laws of Pya/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pyaToken_wrong1 : ¬Law (PyaToken) (fun a => return .int 0) := refutedBy pyaToken_iff () pyaW
/-- The counter is looked for in the class itself. -/
theorem pyaToken_wrong2 : ¬Law (PyaToken) (fun a => rd (.obj 5) "_abc_invalidation_counter") := refutedBy pyaToken_iff () pyaW
theorem pyaToken_wrong3 : ¬Law (PyaToken) (fun a => rd pyaMeta "_abc_negative_cache_version") := refutedBy pyaToken_iff () pyaW
/-- The keywords are lost. -/
theorem pyaNew_wrong1 : ¬Law (PyaNew) (fun a => pyaNew { a with kw := [] }) := refutedBy pyaNew_iff (⟨.obj 4, st "C", V.list [.obj 7], dictOf [(st "a", .obj 8), (st "c", .int 1)], [(cs "k", .int 1)]⟩) pyaW
/-- Abstract methods of the bases are not looked at. -/
theorem pyaNew_wrong2 : ¬Law (PyaNew) (fun a => pyaNew { a with bases := V.list [] }) := refutedBy pyaNew_iff (⟨.obj 4, st "C", V.list [.obj 7], dictOf [(st "a", .obj 8), (st "c", .int 1)], [(cs "k", .int 1)]⟩) pyaW
theorem pyaNew_wrong3 : ¬Law (PyaNew) (fun a => sk "WeakSet" (pyaNew a)) := refutedBy pyaNew_iff (⟨.obj 4, st "C", V.list [.obj 7], dictOf [(st "a", .obj 8), (st "c", .int 1)], [(cs "k", .int 1)]⟩) pyaW
theorem pyaNew_wrong4 : ¬Law (PyaNew) (fun a => ns "_abc_negative_cache_version" (pyaNew a)) := refutedBy pyaNew_iff (⟨.obj 4, st "C", V.list [.obj 7], dictOf [(st "a", .obj 8), (st "c", .int 1)], [(cs "k", .int 1)]⟩) pyaW
/-- The metaclass is given. -/
theorem pyaNew_wrong5 : ¬Law (PyaNew) (fun a => (do let _ ← pyaNew a; return .obj 4)) := refutedBy pyaNew_iff (⟨.obj 4, st "C", V.list [.obj 7], dictOf [(st "a", .obj 8), (st "c", .int 1)], [(cs "k", .int 1)]⟩) pyaW
theorem pyaNew_wrong6 : ¬Law (PyaNew) (fun a => passL "TypeError" (pyaNew a)) := refutedBy pyaNew_iff (⟨.obj 4, st "C", V.list [.obj 7], dictOf [(st "a", .obj 8), (st "c", .int 1)], [(cs "k", .int 1)]⟩) (pyaW [("super().__new__", [oops "TypeError"])])
theorem pyaRegister_wrong1 : ¬Law (PyaRegister) (fun a => sk "add" (pyaRegister a)) := refutedBy pyaRegister_iff (.obj 5, .obj 6) pyaW
/-- It cannot be used as a decorator. -/
theorem pyaRegister_wrong2 : ¬Law (PyaRegister) (fun a => (do let _ ← pyaRegister a; return .none)) := refutedBy pyaRegister_iff (.obj 5, .obj 6) pyaW
/-- The negative caches stay valid. -/
theorem pyaRegister_wrong3 : ¬Law (PyaRegister) (fun a => ns "_abc_invalidation_counter" (pyaRegister a)) := refutedBy pyaRegister_iff (.obj 5, .obj 6) pyaW
theorem pyaRegister_wrong4 : ¬Law (PyaRegister) (fun a => pyaRegister (a.2, a.1)) := refutedBy pyaRegister_iff (.obj 5, .obj 6) pyaW
theorem pyaRegister_wrong5 : ¬Law (PyaRegister) (fun a => (do let _ ← pyaRegister a; return a.1)) := refutedBy pyaRegister_iff (.obj 5, .obj 6) (pyaW [("issubclass", [.ok (.bool true)])])
/-- A cycle is let in. -/
theorem pyaRegister_wrong6 : ¬Law (PyaRegister) (fun a => (do match ← tryL (pyaRegister a) ["RuntimeError"] with | .inl _ => return a.2 | .inr v => return v)) := refutedBy pyaRegister_iff (.obj 5, .obj 6) (pyaW [("issubclass", [.ok (.bool false), .ok (.bool true)])])
theorem pyaRegister_wrong7 : ¬Law (PyaRegister) (fun a => return a.2) := refutedBy pyaRegister_iff (.obj 5, .int 1) pyaW
/-- The file is not handed on. -/
theorem pyaDump_wrong1 : ¬Law (fun a => PyaDump a none) (fun a => argK "print" (fun _ => []) (pyaDump a none)) := refutedBy pyaDump_iff (.obj 5) pyaW
theorem pyaDump_wrong2 : ¬Law (fun a => PyaDump a none) (fun a => pyaDump a (some (.int 1))) := refutedBy pyaDump_iff (.obj 5) pyaW
theorem pyaDump_wrong3 : ¬Law (fun a => PyaDump a none) (fun a => (do let _ ← pyaDump a none; return a)) := refutedBy pyaDump_iff (.obj 5) pyaW
/-- The version is written down without a call. -/
theorem pyaDump_wrong4 : ¬Law (fun a => PyaDump a none) (fun a => sk "get_cache_token" (pyaDump a none)) := refutedBy pyaDump_iff (.obj 5) pyaW
/-- Each line is the same. -/
theorem pyaDump_wrong5 : ¬Law (fun a => PyaDump a none) (fun a => argF "print" (fun _ => [st "_abc_x: 8"]) (pyaDump a none)) := refutedBy pyaDump_iff (.obj 5) pyaW
theorem pyaForget_wrong1 : ¬Law (PyaForget) (fun a => pyaClear a) := refutedBy pyaForget_iff (.obj 5) (pyaW [] [("_abc_registry", o 20)])
theorem pyaForget_wrong2 : ¬Law (PyaForget) (fun a => return .none) := refutedBy pyaForget_iff (.obj 5) (pyaW [] [("_abc_registry", o 20)])
/-- A new registry takes the place of the old one. -/
theorem pyaForget_wrong3 : ¬Law (PyaForget) (fun a => (do let q ← fn "WeakSet"; let _ ← sets a "_abc_registry" q; return .none)) := refutedBy pyaForget_iff (.obj 5) (pyaW [] [("_abc_registry", o 20)])
theorem pyaClear_wrong1 : ¬Law (PyaClear) (fun a => pyaForget a) := refutedBy pyaClear_iff (.obj 5) (pyaW [] [("_abc_registry", o 20)])
/-- The negative cache stays. -/
theorem pyaClear_wrong2 : ¬Law (PyaClear) (fun a => (do let r ← rd a "_abc_cache"; let _ ← me r "clear"; return .none)) := refutedBy pyaClear_iff (.obj 5) pyaW
theorem pyaClear_wrong3 : ¬Law (PyaClear) (fun a => (do let r ← rd a "_abc_negative_cache"; let _ ← me r "clear"; let r ← rd a "_abc_cache"; let _ ← me r "clear"; return .none)) := refutedBy pyaClear_iff (.obj 5) pyaW
/-- The answer of __subclasscheck__() is made a bool. -/
theorem pyaInstance_wrong1 : ¬Law (PyaInstance) (fun a => (do let _ ← pyaInstance a; return .bool true)) := refutedBy pyaInstance_iff (.obj 5, .obj 9) pyaW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
