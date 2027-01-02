import PyLean.TextLibs.Esf.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/encodings/__init__.py: wrong functions that the laws of Esf/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A name that is not in the cache; the module that is imported is the object 5, and its getregentry() gives l. -/
def esfW (l : V) (r : List (String × List A) := []) : World := slW [("__name__", .ok (st "encodings.x")), ("__file__", .ok (st "F"))]
  (r ++ [("get", [.ok esfUnknown, .ok .none, .ok .none]), ("normalize_encoding", [.ok (st "x")]), ("__import__", [o 5]), ("getregentry", [.ok l]), ("len", [.ok (.int 3)]), ("isinstance", [no]), ("callable", [yes]), ("codecs.CodecInfo", [o 60]), ("getaliases", [.ok (V.list [st "a", st "b"])]), ("in", [yes, no])])
def esfF : V := .obj 7
/-- Entries with four, seven and seven members, the last without a name -/
def esf4 : V := V.list [esfF, esfF, .none, .none]
def esf7 : V := V.list [esfF, esfF, .none, .none, .none, .none, st "n"]
def esf7n : V := V.list [esfF, esfF, .none, .none, .none, .none, .none]
/-- An entry that fails at once where a part of the body is tried alone -/
def esfMiss : World := esfW esf4 [("__import__", [oops "ImportError" []])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
