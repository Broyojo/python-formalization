import PyLean.TextLibs.Ciq.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/concurrent/interpreters/_queues.py: wrong functions that the laws of Ciq/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The queue 3, in which there is the item 7 -/
def ciqW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("_id", .ok (.int 3)), ("id", .ok (.int 3)), ("_unbound", .ok (V.list [.int 3, .obj 20])), ("_maxsize", .ok (.int 5)), ("__name__", .ok (st "E"))])
  (r ++ [("ItemInterpreterDestroyed", [.ok (excObj (builtinX "ItemInterpreterDestroyed" ["QueueError", "Exception"] (cs "x")))]), ("()", [.ok (excObj (builtinX "ItemInterpreterDestroyed" ["QueueError", "Exception"] (cs "x")))]), ("_queues.create", [.ok (.int 4)]), ("Queue", [o 30, o 31]), ("_queues.list_all", [.ok (V.list [V.list [.int 0, .int 3, .int (-1)], V.list [.int 4, .int 3, .int (-1)]])]),
    ("_known_queues.__getitem__", [o 33]), ("super().__new__", [o 34]), ("type", [o 35]), ("_queues.get_queue_defaults", [.ok (V.list [.int 3, .int 0])]), ("_set_unbound", [.ok (V.list [.int 3, .obj 21])]), ("_queues.get_maxsize", [.ok (.int 6)]), ("qsize", [.ok (.int 0)]), ("_queues.is_full", [yes]), ("_queues.get_count", [.ok (.int 2)]),
    ("time.monotonic", [.ok (.int 10), .ok (.int 12), .ok (.int 15)]), ("_queues.get", [.ok (V.list [.int 7, .none])]), ("put_nowait", [o 36]), ("get_nowait", [o 37])])
def ciqNo (n : String) : List (String × A) := [(n, oops "AttributeError" ["Exception"])]
def ciqOver : A := oops "QueueFull" ["QueueError", "RuntimeError", "Full", "Exception"]
def ciqBare : A := oops "QueueEmpty" ["QueueError", "RuntimeError", "Empty", "Exception"]
def ciqLost : A := oops "QueueNotFoundError" ["QueueError", "RuntimeError", "Exception"]
def ciqKey : A := oops "KeyError" ["LookupError"]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
