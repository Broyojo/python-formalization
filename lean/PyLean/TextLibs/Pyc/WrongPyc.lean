import PyLean.TextLibs.Pyc.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/_pyrepl/commands.py: wrong functions that the laws of Pyc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A command of the reader 20 with the console 21; the place is 2 and there are 3 characters. -/
def pycW (at_ : List (String × A) := []) (r : List (String × List A) := []) : World := slW (at_ ++ [("reader", o 20), ("console", o 21), ("event", .ok (Ut.listV [st "a"])), ("event_name", .ok (st "left")), ("pos", .ok (.int 2)), ("arg", .ok .none), ("buffer", .ok (Ut.listV [st "a", st "b", st "c"])), ("kill_ring", .ok (Ut.listV [st "x", st "y"])),
    ("paste_mode", no), ("data", .ok (st "d")), ("history", .ok (Ut.listV [st "h", st "i"])), ("posxy", .ok (.int 9))])
  (r ++ [("get_arg", [.ok (.int 2)]), ("bol", [.ok (.int 1)]), ("eol", [.ok (.int 3)]), ("bow", [.ok (.int 1)]), ("eow", [.ok (.int 3)]), ("getpending", [o 22]), ("os.getpid", [.ok (.int 12)]), ("issubclass", [yes]), ("RenderedScreen.empty", [o 23]), ("suspend", [o 24]), ("_sitebuiltins._Helper", [o 25]), ("get_pager", [o 26]), ("gethistoryfile", [.ok (st "/h")]), ("time.time", [.ok (.int 5), .ok (.int 7)])])
/-- The digits come after this arg. -/
def pycAt (a : Int) (e : String) : World := pycW [("arg", .ok (.int a)), ("event", .ok (Ut.listV [st e]))]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
