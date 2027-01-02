import PyLean.TextLibs.Cip.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/concurrent/interpreters/_crossinterp.py: wrong functions that the laws of Cip/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A name that is set, and a class with a text about itself. -/
def cipW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("name", .ok (st "singleton")), ("__doc__", .ok (st "a cross-interpreter container, cross-interpreter")), ("_MODULE", .ok (st "m")), ("_NAME", .ok (st "N")), ("__get__", o 20)])
  (r ++ [("classmethod", [o 21]), ("type", [o 22]), ("object.__new__", [o 23]), ("getter", [o 24]), ("", [.ok (excObj (builtinX "QueueError" [] (cs "gone")))])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
