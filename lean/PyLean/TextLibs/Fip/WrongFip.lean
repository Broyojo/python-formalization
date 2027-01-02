import PyLean.TextLibs.Fip.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/concurrent/futures/interpreter.py: wrong functions that the laws of Fip/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- An interpreter .obj 20 with the queue .obj 21 is there. -/
def fipW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("interp", o 20), ("results", o 21), ("initdata", .ok (V.list [.obj 9])), ("stderr", o 22)])
  (r ++ [("interpreters.create", [o 23]), ("interpreters.create_queue", [o 24]), ("WorkerContext.prepare", [o 25]), ("bool", [.ok (.bool true)]), ("call", [o 26]), ("get", [.ok .none]), ("_counter", [.ok (.int 7)]), ("", [o 27])])
def fipNone : List (String × A) := [("interp", .ok .none)]
/-- The function raises e, and then put() answers r. -/
def fipBad (e : String) (r : A := .ok .none) : World := fipW [("", [oops e ["Exception"]]), ("put", [r, .ok .none])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
