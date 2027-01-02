import PyLean.TextLibs.Ctp.WrongCtp

/-! Lib/ctypes/__init__.py: wrong functions that the laws of Ctp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- There is no room for the NUL at the end. -/
theorem ctpBytes_wrong1 : ¬Law (CtpBytes) (fun a => ctpBytes (a.1, some (.int 2))) := refutedBy ctpBytes_iff (ctpB, none) ctpW
/-- No event is told to the hooks. -/
theorem ctpBytes_wrong2 : ¬Law (CtpBytes) (fun a => sk "_sys.audit" (ctpBytes a)) := refutedBy ctpBytes_iff (ctpB, none) ctpW
/-- The buffer stays empty. -/
theorem ctpBytes_wrong3 : ¬Law (CtpBytes) (fun a => ns "value" (ctpBytes a)) := refutedBy ctpBytes_iff (ctpB, none) ctpW
/-- size is not looked at. -/
theorem ctpBytes_wrong4 : ¬Law (CtpBytes) (fun a => ctpBytes (a.1, none)) := refutedBy ctpBytes_iff (ctpB, some (.int 9)) ctpW
/-- A size of 0 is taken as if it was left out. -/
theorem ctpBytes_wrong5 : ¬Law (CtpBytes) (fun a => ctpBytes (a.1, some .none)) := refutedBy ctpBytes_iff (ctpB, some (.int 0)) ctpW
/-- The hooks get the number twice. -/
theorem ctpBytes_wrong6 : ¬Law (CtpBytes) (fun a => argF "_sys.audit" (fun l => [st "ctypes.create_string_buffer", .int 5, l.getD 2 .none]) (ctpBytes a)) := refutedBy ctpBytes_iff (.int 5, none) ctpW
/-- A text is no error. -/
theorem ctpBytes_wrong7 : ¬Law (CtpBytes) (fun a => return .none) := refutedBy ctpBytes_iff (st "ab", none) ctpW
/-- The size of a wchar_t is not asked. -/
theorem ctpText_wrong1 : ¬Law (CtpText) (fun a => ctpText (a.1, some (.int 3))) := refutedBy ctpText_iff (st "ab", none) ctpW
/-- size is not looked at. -/
theorem ctpText_wrong2 : ¬Law (CtpText) (fun a => ctpText (a.1, none)) := refutedBy ctpText_iff (st "ab", some (.int 9)) ctpW
/-- A character above U+FFFF takes one wchar_t also where this has two bytes. -/
theorem ctpText_wrong3 : ¬Law (CtpText) (fun a => hear "sizeof" (.ok (.int 4)) (ctpText a)) := refutedBy ctpText_iff (.str [65, 66000], none) (ctpW [] [("sizeof", [.ok (.int 2)])])
/-- The buffer is one of bytes. -/
theorem ctpText_wrong4 : ¬Law (CtpText) (fun a => argF "*" (fun l => [cls "c_char", l.getD 1 .none]) (ctpText a)) := refutedBy ctpText_iff (st "ab", none) ctpW
theorem ctpText_wrong5 : ¬Law (CtpText) (fun a => ns "value" (ctpText a)) := refutedBy ctpText_iff (st "ab", none) ctpW
/-- The event has the name of the other function. -/
theorem ctpText_wrong6 : ¬Law (CtpText) (fun a => argF "_sys.audit" (fun l => [st "ctypes.create_string_buffer", l.getD 1 .none, l.getD 2 .none]) (ctpText a)) := refutedBy ctpText_iff (st "ab", none) ctpW
theorem ctpArray_wrong1 : ¬Law (CtpArray) (fun a => fn "*" [a.2, a.1]) := refutedBy ctpArray_iff (.obj 5, .int 3) ctpW
theorem ctpArray_wrong2 : ¬Law (CtpArray) (fun a => ctpArray (a.1, .int 4)) := refutedBy ctpArray_iff (.obj 5, .int 3) ctpW
theorem ctpArray_wrong3 : ¬Law (CtpArray) (fun a => return .none) := refutedBy ctpArray_iff (.obj 5, .int 3) ctpW
/-- use_errno is not looked at. -/
theorem ctpFunc_wrong1 : ¬Law (CtpFunc) (fun a => ctpFunc { a with kw := [] }) := refutedBy ctpFunc_iff (⟨.obj 5, V.list [.obj 6], [(cs "use_errno", .bool true)]⟩) ctpNo
/-- The flag of the other keyword -/
theorem ctpFunc_wrong2 : ¬Law (CtpFunc) (fun a => ctpFunc { a with kw := [(cs "use_last_error", .bool true)] }) := refutedBy ctpFunc_iff (⟨.obj 5, V.list [.obj 6], [(cs "use_errno", .bool true)]⟩) ctpNo
/-- The argument types are left out. -/
theorem ctpFunc_wrong3 : ¬Law (CtpFunc) (fun a => ctpFunc { a with args := .nil }) := refutedBy ctpFunc_iff (⟨.obj 5, V.list [.obj 6], [(cs "use_errno", .bool true)]⟩) ctpNo
/-- The class is not put into the table. -/
theorem ctpFunc_wrong4 : ¬Law (CtpFunc) (fun a => sk "[]=" (ctpFunc a)) := refutedBy ctpFunc_iff (⟨.obj 5, V.list [.obj 6], [(cs "use_errno", .bool true)]⟩) ctpNo
/-- Nothing is made when the table has none. -/
theorem ctpFunc_wrong5 : ¬Law (CtpFunc) (fun a => (do let v ← lift (itemGet ctpFuncs (V.list [a.res, a.args, .int 9])); return v)) := refutedBy ctpFunc_iff (⟨.obj 5, V.list [.obj 6], [(cs "use_errno", .bool true)]⟩) ctpNo
/-- A keyword that is not known is passed over. -/
theorem ctpFunc_wrong6 : ¬Law (CtpFunc) (fun a => ctpProto a.res a.args (.int 1)) := refutedBy ctpFunc_iff ⟨.obj 5, .nil, [(cs "x", .none)]⟩ ctpNo
/-- The text names the keywords that are known too. -/
theorem ctpFunc_wrong7 : ¬Law (CtpFunc) (fun a => (do let t ← lift (repA (listV [st "use_errno", st "x"])); fail (valueX (cs "unexpected keyword argument(s) dict_keys(" ++ (t ++ cs ")"))))) := refutedBy ctpFunc_iff ⟨.obj 5, .nil, [(cs "use_errno", .bool false), (cs "x", .none)]⟩ ctpNo
/-- The class is looked for in the table. -/
theorem ctpPy_wrong1 : ¬Law (CtpPy) (fun a => ctpFunc ⟨a.1, a.2, []⟩) := refutedBy ctpPy_iff (.obj 5, V.list [.obj 6]) ctpW
/-- The flag for the Python API is not set. -/
theorem ctpPy_wrong2 : ¬Law (CtpPy) (fun a => (do let c ← fn "class" [st "CFunctionType", cls "_CFuncPtr", dictOf [(st "_argtypes_", a.2), (st "_restype_", a.1), (st "_flags_", .int 1)]]; return c)) := refutedBy ctpPy_iff (.obj 5, V.list [.obj 6]) ctpW
theorem ctpPy_wrong3 : ¬Law (CtpPy) (fun a => ctpPy (a.1, .nil)) := refutedBy ctpPy_iff (.obj 5, V.list [.obj 6]) ctpW
/-- The type of the class is not read. -/
theorem ctpSize_wrong1 : ¬Law (CtpSize) (fun a => ctpSize (a.1, some (st "P"))) := refutedBy ctpSize_iff (.obj 5, none) ctpW
/-- Different sizes are no error. -/
theorem ctpSize_wrong2 : ¬Law (CtpSize) (fun a => hear "calcsize" (.ok (.int 4)) (ctpSize a)) := refutedBy ctpSize_iff (.obj 5, none) (ctpW [] [("calcsize", [.ok (.int 8)]), ("str", [.ok (st "T")])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
