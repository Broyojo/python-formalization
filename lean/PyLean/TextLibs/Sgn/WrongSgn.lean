import PyLean.TextLibs.Sgn.Model
import PyLean.TextLibs.Cpr.WrongCpr

/-! Lib/signal.py: wrong functions that the laws of Sgn/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Three numbers, the first and the last of which are equal; the second has a member of the class. -/
def ssgW (r : List (String × List A) := []) : World := slW [("__doc__", .ok (st "doc"))] (r ++ [("()", [oops "ValueError", o 20, oops "ValueError"]), ("", [oops "ValueError", o 20, oops "ValueError"]), ("isinstance", [no]), ("int", [.ok (.int 5)]), ("_signal.signal", [.ok (.int 7)]), ("_signal.getsignal", [.ok (.int 7)]), ("_signal.sigwait", [.ok (.int 7)]),
  ("_signal.pthread_sigmask", [.ok (V.list [.int 1, .int 2, .int 1])]), ("_signal.sigpending", [.ok (V.list [.int 1, .int 2, .int 1])]), ("_signal.valid_signals", [.ok (V.list [.int 1, .int 2, .int 1])])])
/-- Each number has a member. -/
def ssgE : World := ssgW [("", [o 20])]
def ssgStop : World := ssgW [("", [oops "StopIteration"])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
