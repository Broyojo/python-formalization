import PyLean.TextLibs.Clz.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/_colorize.py: wrong functions that the laws of Clz/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A section with the fields a and b, a file that is a terminal, and no variable of the environment but TERM. -/
def clzW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("__dataclass_fields__", .ok (V.list [st "a", st "b"])), ("a", .ok (.int 1)), ("b", .ok (.int 2)), ("flags", o 21), ("ignore_environment", .ok (.bool false)), ("platform", .ok (st "linux")), ("stdout", o 22)])
  (r ++ [("type", [o 30]), ("", [o 31]), ("_name_to_value", [o 32]), ("iter", [o 33]), ("no_colors", [o 41, o 42, o 43]), ("ANSIColors", [o 50]), ("can_colorize", [.ok (.bool false)]), ("os.environ.get", [.ok .none]), ("fileno", [.ok (.int 1)]), ("os.isatty", [.ok (.bool true)]), ("isatty", [.ok (.bool true)]), ("isinstance", [.ok (.bool true)])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
