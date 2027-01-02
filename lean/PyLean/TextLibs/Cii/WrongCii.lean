import PyLean.TextLibs.Cii.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/concurrent/interpreters/__init__.py: wrong functions that the laws of Cii/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The interpreter 3, which is counted, and an exception of it that is told as `E: m` -/
def ciiW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("formatted", .ok (st "F")), ("type", o 20), ("msg", .ok (st "m")), ("__name__", .ok (st "E")), ("excinfo", o 21), ("errdisplay", .ok (st "T")), ("id", .ok (.int 3)), ("_id", .ok (.int 3)), ("_ownsref", .ok (.bool true)), ("_whence", .ok (.int 5))])
  (r ++ [("super().__str__", [.ok (st "S")]), ("_interpreters.create", [.ok (.int 4)]), ("Interpreter", [o 30, o 31, o 32]), ("_interpreters.list_all", [.ok (V.list [V.list [.int 0, .int 1], V.list [.int 4, .int 5]])]), ("_interpreters.get_current", [.ok (V.list [.int 4, .int 5])]), ("_interpreters.get_main", [.ok (V.list [.int 0, .int 1])]),
    ("_interpreters.whence", [.ok (.int 2)]), ("_known.__getitem__", [o 33]), ("super().__new__", [o 34]), ("type", [o 35]), ("hash", [.ok (.int 9)]), ("isinstance", [no]), ("int", [.ok (.int 3)]), ("_interpreters.is_running", [yes]), ("dict", [.ok (dictOf [(st "x", .int 1), (st "k", .int 2)])]),
    ("_interpreters.exec", [.ok .none]), ("_interpreters.call", [.ok (V.list [.int 7, .none])]), ("ExecutionFailed", [.ok (excObj (builtinX "ExecutionFailed" ["Exception"] (cs "x")))]), ("threading.Thread", [o 36]), ("_call", [o 37])])
/-- The text of the exception is not there. -/
def ciiBare (t : A := o 20) (m : A := .ok (st "m")) (n : A := .ok (st "E")) : World := ciiW [] [("formatted", .ok (st "")), ("type", t), ("msg", m), ("__name__", n)]
/-- The interpreter is not known. -/
def ciiGone (r : List (String × List A) := []) : World := ciiW (r ++ [("_known.__getitem__", [oops "KeyError" ["LookupError"]])])
def ciiLost : A := oops "InterpreterNotFoundError" ["InterpreterError", "Exception"]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
