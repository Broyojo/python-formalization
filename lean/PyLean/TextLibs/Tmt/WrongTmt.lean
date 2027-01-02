import PyLean.TextLibs.Tmt.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/timeit.py: wrong functions that the laws of Tmt/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A Timer, and the functions of the outside that it uses -/
def tmtW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("src", .ok (st "a\nb")), ("inner", o 30), ("timer", o 31)])
  (r ++ [("compile", [o 20]), ("exec", [o 21]), ("_globals", [o 22]), ("callable", [yes]), ("itertools.repeat", [o 23]), ("gc.isenabled", [yes]), ("gc.disable", [.ok .none]), ("gc.enable", [.ok .none]), ("", [.ok (.int 7)]), ("traceback.print_exc", [.ok .none]), ("timeit", [.ok (.int 0), .ok (.int 1), .ok (.int 2)]), ("repeat", [o 24]), ("Timer", [o 25])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
