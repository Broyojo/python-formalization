import PyLean.TextLibs.Ctp.WrongCtp

/-! Lib/ctypes/__init__.py: wrong functions that the laws of Ctp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- typecode is not looked at. -/
theorem ctpSize_wrong3 : ¬Law (CtpSize) (fun a => (do let _ ← ctpSize (a.1, none); return .none)) := refutedBy ctpSize_iff (.obj 5, some (st "P")) ctpW
/-- The two numbers are swapped in the text. -/
theorem ctpSize_wrong4 : ¬Law (CtpSize) (fun a => (do let _ ← fn "sizeof" [a.1]; let _ ← fn "calcsize" [st "P"]; let t ← lift (strA a.1); fail (builtinX "SystemError" [] (cs "sizeof(" ++ (t ++ cs ") wrong: 8 instead of 4"))))) := refutedBy ctpSize_iff (.obj 5, some (st "P")) (ctpW [] [("calcsize", [.ok (.int 8)]), ("str", [.ok (st "T")])])
/-- A NULL pointer is an error. -/
theorem ctpObject_wrong1 : ¬Law (CtpObject) (fun a => fn "super().__repr__" []) := refutedBy ctpObject_iff (.obj 5) (ctpW [] [("super().__repr__", [oops "ValueError"])])
theorem ctpObject_wrong2 : ¬Law (CtpObject) (fun a => (do let _ ← ctpObject a; return st "C(NULL)")) := refutedBy ctpObject_iff (.obj 5) (ctpW [] [("super().__repr__", [oops "ValueError"])])
/-- The ValueError is over when the class is asked. -/
theorem ctpObject_wrong3 : ¬Law (CtpObject) (fun a => argK "type" (fun _ => []) (ctpObject a)) := refutedBy ctpObject_iff (.obj 5) (ctpW [] [("super().__repr__", [oops "ValueError"])])
/-- The text for NULL is given for each object. -/
theorem ctpObject_wrong4 : ¬Law (CtpObject) (fun a => (do let c ← fn "type" [a]; let n ← rd c "__name__"; let n ← lift (strA n); return .str (n ++ cs "(<NULL>)"))) := refutedBy ctpObject_iff (.obj 5) ctpW
/-- The value itself is shown, not the address. -/
theorem ctpAddr_wrong1 : ¬Law (CtpAddr) (fun a => (do let v ← rd a "value"; let v ← lift (strA v); return .str (cs "C(" ++ (v ++ cs ")")))) := refutedBy ctpAddr_iff (.obj 5) ctpW
/-- The address is read first. -/
theorem ctpAddr_wrong2 : ¬Law (CtpAddr) (fun a => (do let p ← me (cls "c_void_p") "from_buffer" [a]; let v ← rd p "value"; let c ← rd a "__class__"; let n ← rd c "__name__"; let n ← lift (strA n); let v ← lift (strA v); return .str (n ++ (cs "(" ++ (v ++ cs ")"))))) := refutedBy ctpAddr_iff (.obj 5) ctpW
theorem ctpAddr_wrong3 : ¬Law (CtpAddr) (fun a => (do let _ ← ctpAddr a; return st "C(0x9)")) := refutedBy ctpAddr_iff (.obj 5) ctpW
/-- No new type is made. -/
theorem ctpPointerTo_wrong1 : ¬Law (CtpPointerTo) (fun a => (do let p ← tryA a "__pointer_type__"; optL p (fun q => return q) (return cls "c_void_p"))) := refutedBy ctpPointerTo_iff (.obj 5) ctpNo
/-- The type that the class knows is not looked at. -/
theorem ctpPointerTo_wrong2 : ¬Law (CtpPointerTo) (fun a => ctpMake a) := refutedBy ctpPointerTo_iff (.obj 5) ctpNo
/-- The name of the class is left out. -/
theorem ctpPointerTo_wrong3 : ¬Law (CtpPointerTo) (fun a => argF "type" (fun l => match l with | [_, b, d] => [st "LP_", b, d] | l => l) (ctpPointerTo a)) := refutedBy ctpPointerTo_iff (.obj 5) ctpNo
/-- The new type does not know its target. -/
theorem ctpPointerTo_wrong4 : ¬Law (CtpPointerTo) (fun a => argF "type" (fun l => match l with | [n, b, _] => [n, b, dictOf []] | l => l) (ctpPointerTo a)) := refutedBy ctpPointerTo_iff (.obj 5) ctpNo
/-- None gets a new type. -/
theorem ctpPointerTo_wrong5 : ¬Law (CtpPointerTo) (fun a => ctpMake a) := refutedBy ctpPointerTo_iff .none ctpNo
/-- There is no warning for a text. -/
theorem ctpPointerTo_wrong6 : ¬Law (CtpPointerTo) (fun a => sk "warnings._deprecated" (ctpPointerTo a)) := refutedBy ctpPointerTo_iff (st "abc") ctpNo
/-- The type for a text is not kept. -/
theorem ctpPointerTo_wrong7 : ¬Law (CtpPointerTo) (fun a => sk "[]=" (ctpPointerTo a)) := refutedBy ctpPointerTo_iff (st "abc") ctpNo
/-- The pointer is NULL. -/
theorem ctpPointer_wrong1 : ¬Law (CtpPointer) (fun a => (do let t ← fn "type" [a]; let t ← fn "POINTER" [t]; let p ← app t []; return p)) := refutedBy ctpPointer_iff (.obj 5) ctpW
/-- The pointer type of the object itself -/
theorem ctpPointer_wrong2 : ¬Law (CtpPointer) (fun a => (do let t ← fn "POINTER" [a]; let p ← app t [a]; return p)) := refutedBy ctpPointer_iff (.obj 5) ctpW
theorem ctpPointer_wrong3 : ¬Law (CtpPointer) (fun a => (do let t ← fn "type" [a]; let p ← app t [a]; return p)) := refutedBy ctpPointer_iff (.obj 5) ctpW
theorem ctpPut_wrong1 : ¬Law (CtpPut) (fun a => sk "warnings._deprecated" (ctpPut a)) := refutedBy ctpPut_iff (.obj 5, .obj 6, .obj 7) ctpW
/-- The table is written too. -/
theorem ctpPut_wrong2 : ¬Law (CtpPut) (fun a => (do let _ ← ctpPut a; let _ ← lift (itemSet ctpFall a.2.1 a.2.2); return V.none)) := refutedBy ctpPut_iff (.obj 5, .obj 6, .obj 7) ctpW
/-- A class that cannot keep it loses it. -/
theorem ctpPut_wrong3 : ¬Law (CtpPut) (fun a => passL "AttributeError" (do let _ ← fn "warnings._deprecated" [ctpOld] [(cs "remove", V.list [.int 3, .int 19])]; let _ ← sets a.2.1 "__pointer_type__" a.2.2; return V.none)) := refutedBy ctpPut_iff (.obj 5, .obj 6, .obj 7) (ctpW [] [("setattr", [oops "AttributeError"])])
theorem ctpPut_wrong4 : ¬Law (CtpPut) (fun a => ctpPut (a.1, a.2.2, a.2.1)) := refutedBy ctpPut_iff (.obj 5, .obj 6, .obj 7) ctpW
theorem ctpTake_wrong1 : ¬Law (CtpTake) (fun a => sk "warnings._deprecated" (ctpTake a)) := refutedBy ctpTake_iff (.obj 5, .obj 6) ctpW
/-- A class without a pointer type gives None. -/
theorem ctpTake_wrong2 : ¬Law (CtpTake) (fun a => ctpGet (a.1, a.2, none)) := refutedBy ctpTake_iff (.obj 5, .obj 6) ctpNo
/-- Only the table is asked. -/
theorem ctpTake_wrong3 : ¬Law (CtpTake) (fun a => (do let _ ← fn "warnings._deprecated" [ctpOld] [(cs "remove", V.list [.int 3, .int 19])]; let v ← lift (itemGet ctpFall a.2); return v)) := refutedBy ctpTake_iff (.obj 5, .obj 6) ctpW
/-- A KeyError comes out. -/
theorem ctpGet_wrong1 : ¬Law (CtpGet) (fun a => ctpTake (a.1, a.2.1)) := refutedBy ctpGet_iff (.obj 5, .obj 6, none) ctpNo
/-- default is not handed on. -/
theorem ctpGet_wrong2 : ¬Law (CtpGet) (fun a => ctpGet (a.1, a.2.1, none)) := refutedBy ctpGet_iff (.obj 5, .obj 6, some (.int 3)) ctpNo
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
