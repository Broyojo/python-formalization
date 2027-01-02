import PyLean.TextLibs.Asl.WrongAsl

/-! Lib/_apple_support.py: wrong functions that the laws of Asl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A NUL goes to the log as it is. -/
theorem aslPut_wrong2 : ¬Law (AslPut aslKinds) (fun a => (do let f ← rd a.1 "log_write"; let n ← rd a.1 "level"; let _ ← app f [n, a.2]; return .int 2)) := refutedBy aslPut_iff (.obj 5, bytesV [65, 0]) aslW
/-- The level is lost. -/
theorem aslPut_wrong3 : ¬Law (AslPut aslKinds) (fun a => (do let f ← rd a.1 "log_write"; let _ ← app f [bytesV [65, 192, 128]]; return .int 2)) := refutedBy aslPut_iff (.obj 5, bytesV [65, 0]) aslW
/-- Nothing at all is written too. -/
theorem aslPut_wrong4 : ¬Law (AslPut aslKinds) (fun a => (do let f ← rd a.1 "log_write"; let n ← rd a.1 "level"; let _ ← app f [n, bytesV []]; return .int 0)) := refutedBy aslPut_iff (.obj 5, bytesV []) aslW
theorem aslPut_wrong5 : ¬Law (AslPut aslKinds) (fun a => return .int 0) := refutedBy aslPut_iff (.obj 5, .none) aslW
/-- Only bytes are taken. -/
theorem aslPut_wrong6 : ¬Law (AslPut aslKinds) (fun a => fail (typeX (cs "write() argument must be bytes-like, not NoneType"))) := refutedBy aslPut_iff (.obj 5, .obj 8) aslW
/-- The TypeError of memoryview() goes on. -/
theorem aslPut_wrong7 : ¬Law (AslPut aslKinds) (fun a => fail (typeX (cs "x"))) := refutedBy aslPut_iff (.obj 5, .obj 8) (aslW [("memoryview", [oops "TypeError"])])
/-- Each exception becomes the TypeError. -/
theorem aslPut_wrong8 : ¬Law (AslPut aslKinds) (fun a => fail (typeX (cs "write() argument must be bytes-like, not Path"))) := refutedBy aslPut_iff (.obj 5, .obj 8) (aslW [("memoryview", [oops "BufferError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
