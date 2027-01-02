import PyLean.TextLibs.Ctp.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/ctypes/__init__.py: wrong functions that the laws of Ctp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Types, tables and functions of the outside -/
def ctpW (at_ : List (String × A) := []) (r : List (String × List A) := []) : World := slW (at_ ++ [("__name__", .ok (st "C")), ("__class__", o 40), ("_type_", .ok (st "l")), ("value", .ok (.int 9)), ("name", .ok (st "posix")), ("platform", .ok (st "linux")), ("executable", .ok (st "/p/x")), ("RTLD_MEMBER", .ok (.int 4)), ("RTLD_NOW", .ok (.int 2)), ("_func_flags_", .ok (.int 1)), ("_func_restype_", o 41), ("_name", .ok (st "n")), ("_handle", .ok (.int 255)), ("from_param", o 42)])
  (r ++ [("*", [o 50]), ("", [o 51]), ("sizeof", [.ok (.int 4)]), ("calcsize", [.ok (.int 4)]), ("class", [o 52]), ("[]", [o 53]), ("type", [o 54]), ("POINTER", [o 55]), ("from_buffer", [o 56]), ("get", [o 57]), ("id", [.ok (.int 16)]), ("_os.fspath", [.ok (st "p")]), ("_load_library", [.ok (.int 7)]), ("_dlopen", [.ok (.int 8)]), ("open", [o 58]), ("with", [o 59]), ("with end", [no]), ("join", [.ok (st "/p/y")]), ("read", [.ok (st " y\n")]), ("_os.path.dirname", [.ok (st "/p")]), ("__getitem__", [o 60]), ("_FuncPtr", [o 61]), ("_dlltype", [o 62]), ("super().__repr__", [.ok (st "r")]), ("getattr", [o 63])])
/-- The class knows no pointer type, and no table has one. -/
def ctpNo : World := ctpW [("__pointer_type__", oops "AttributeError")] [("[]", [oops "KeyError" ["LookupError"]])]
/-- Objects of a class C; object 7 is a text of a subclass of str. -/
def ctpKinds : Kinds := { name := fun _ => cs "C", base := fun n => if n = 7 then some (st "n") else none }
def ctpB : V := bytesV (cs "ab")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
