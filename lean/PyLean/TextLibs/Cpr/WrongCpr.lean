import PyLean.TextLibs.Cpr.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/copyreg.py: wrong functions that the laws of Cpr/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Classes and tables of the outside, which have no code yet -/
def crgW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("real", o 20), ("imag", o 21), ("__args__", o 22), ("__thisclass__", o 23), ("__self__", o 24), ("__class__", .ok (.obj 40)), ("__mro__", .ok (V.list [.obj 40, .obj 41])), ("__flags__", .ok (.int 512)), ("__name__", .ok (st "_C")), ("__getstate__", o 26), ("__slots__", .ok (st "__a")), ("__dict__", o 27)])
  (r ++ [("isinstance", [no, yes]), ("__new__", [o 30]), ("!=", [yes]), ("bool", [yes]), ("get", [.ok .none]), ("==", [no]), ("in", [no, no]), ("[]", [.ok (st "__a")]), ("type", [o 40]), ("callable", [yes])])
/-- Tables that hold the code 5 for ("m", "n") -/
def crgHas : World := crgW [("get", [.ok (.int 5), .ok (V.list [st "m", st "n"])]), ("in", [yes, yes])]
def crgK : V × V × V := (st "m", st "n", .int 5)
/-- The object is made by the class 41, which is no heap type. -/
def crgOld : World := crgW [("isinstance", [no]), ("", [o 50])] [("__mro__", .ok (V.list [.obj 41])), ("__flags__", .ok (.int 0)), ("__slots__", .ok .none)]
/-- An object without slots -/
def crgNo : World := crgW [("", [o 50])] [("__slots__", .ok .none)]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
