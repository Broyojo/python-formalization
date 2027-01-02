import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/hashlib.py: wrong functions that the laws of Hsl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def hslW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("__name__", .ok (st "C")), ("getbuffer", oops "AttributeError"), ("openssl_md5", o 33), ("md5", o 34), ("sha224", o 35), ("sha256", o 36)])
  (r ++ [("get", [.ok .none, o 20]), ("import", [o 21]), ("type", [o 22]), ("__get_builtin_constructor", [o 23]), ("_hashlib.new", [o 24]), ("new", [o 25]), ("", [o 26]), ("update", [.ok .none]), ("bytearray", [o 27]), ("memoryview", [o 28]), ("view[:size]", [o 29])])
/-- A file whose reads give 5 and 0 -/
def hslF (l : List A := [.ok (.int 5), .ok (.int 0)]) : World := hslW [("readable", [yes]), ("readinto", l)]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
