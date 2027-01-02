import PyLean.TextLibs.Pya.WrongPya

/-! Lib/_py_abc.py: wrong functions that the laws of Pya/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pyaInstance_wrong2 : ¬Law (PyaInstance) (fun a => pyaSub a) := refutedBy pyaInstance_iff (.obj 5, .obj 9) pyaW
theorem pyaInstance_wrong3 : ¬Law (PyaInstance) (fun a => (do let _ ← pyaInstance a; return .bool true)) := refutedBy pyaInstance_iff (.obj 5, .obj 9) (pyaW [("in", [.ok (.bool false), .ok (.bool true)])])
/-- Of two classes the answer itself is given, as the C version gives it. -/
theorem pyaInstance_wrong4 : ¬Law (PyaInstance) (fun a => (do let _ ← pyaInstance a; return .obj 50)) := refutedBy pyaInstance_iff (.obj 5, .obj 9) (pyaW [("type", [o 7])])
/-- Without a __class__ there is an error. -/
theorem pyaInstance_wrong5 : ¬Law (PyaInstance) (fun a => (do let _ ← rd a.2 "__class__"; fail (builtinX "AttributeError" [] (cs "x")))) := refutedBy pyaInstance_iff (.obj 5, .obj 9) (pyaW [] [("__class__", oops "AttributeError")])
/-- A StopIteration goes on as it is. -/
theorem pyaInstance_wrong6 : ¬Law (PyaInstance) (fun a => (do match ← tryL (pyaInstance a) ["RuntimeError"] with | .inl _ => fail (builtinX "StopIteration" [] (cs "x")) | .inr v => return v)) := refutedBy pyaInstance_iff (.obj 5, .obj 9) (pyaW [("type", [o 7]), ("__subclasscheck__", [oops "StopIteration"])])
theorem pyaSub_wrong1 : ¬Law (PyaSub) (fun a => (do let _ ← pyaSub a; return .bool true)) := refutedBy pyaSub_iff (.obj 5, .obj 6) pyaW
/-- The answer is not kept. -/
theorem pyaSub_wrong2 : ¬Law (PyaSub) (fun a => sk "add" (pyaSub a)) := refutedBy pyaSub_iff (.obj 5, .obj 6) pyaW
/-- Only the registry is searched. -/
theorem pyaSub_wrong3 : ¬Law (PyaSub) (fun a => sk "__subclasses__" (pyaSub a)) := refutedBy pyaSub_iff (.obj 5, .obj 6) pyaW
theorem pyaSub_wrong4 : ¬Law (PyaSub) (fun a => sk "add" (pyaSub a)) := refutedBy pyaSub_iff (.obj 5, .obj 6) (pyaW [("issubclass", [.ok (.bool true)])])
/-- An old negative cache is kept. -/
theorem pyaSub_wrong5 : ¬Law (PyaSub) (fun a => sk "WeakSet" (pyaSub a)) := refutedBy pyaSub_iff (.obj 5, .obj 6) (pyaW [] [("_abc_negative_cache_version", .ok (.int 2))])
theorem pyaSub_wrong6 : ¬Law (PyaSub) (fun a => ns "_abc_negative_cache_version" (pyaSub a)) := refutedBy pyaSub_iff (.obj 5, .obj 6) (pyaW [] [("_abc_negative_cache_version", .ok (.int 2))])
theorem pyaSub_wrong7 : ¬Law (PyaSub) (fun a => (do let _ ← pyaSub a; return .bool false)) := refutedBy pyaSub_iff (.obj 5, .obj 6) (pyaW [("__subclasshook__", [.ok (.bool true)])])
theorem pyaSub_wrong8 : ¬Law (PyaSub) (fun a => return .bool false) := refutedBy pyaSub_iff (.obj 5, .int 1) pyaW
/-- An answer of the hook that is no bool is taken. -/
theorem pyaSub_wrong9 : ¬Law (PyaSub) (fun a => (do match ← tryL (pyaSub a) ["AssertionError"] with | .inl _ => return .int 1 | .inr v => return v)) := refutedBy pyaSub_iff (.obj 5, .obj 6) (pyaW [("__subclasshook__", [.ok (.int 1)])])
/-- With the text of the C version -/
theorem pyaSub_wrong10 : ¬Law (PyaSub) (fun a => fail (builtinX "AssertionError" [] (cs "__subclasshook__ must return either False, True, or NotImplemented"))) := refutedBy pyaSub_iff (.obj 5, .obj 6) (pyaW [("__subclasshook__", [.ok (.int 1)])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
