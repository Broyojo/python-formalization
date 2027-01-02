import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/_sitebuiltins.py: wrong functions that the laws of Sbi/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- self is .obj 5; its lines are not made yet. -/
def sbiW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("name", .ok (st "quit")), ("eof", .ok (st "Ctrl-D")), ("stdin", o 20), ("_Printer__lines", .ok (listV [])), ("_Printer__filenames", .ok (listV [st "/a", st "/b"])), ("_Printer__data", .ok (st "u\nv")), ("_Printer__name", .ok (st "license")), ("MAXLINES", .ok (.int 23))])
  (r ++ [("close", [.ok .none]), ("SystemExit", [.ok (excObj (builtinX "SystemExit" [] (cs "x")))]), ("import", [o 21]), ("os.path.join", [.ok (st "/x/a"), .ok (st "/x/b"), .ok (st "/y/a")]), ("open", [o 22, o 23]), ("with", [o 24]), ("read", [.ok (st "one\ntwo"), .ok (st "other")]), ("with end", [.ok .none]), ("_Printer__setup", [.ok .none]), ("", [o 25]), ("print", [.ok .none]), ("pydoc.help", [o 26])])
def sbiFull : World := sbiW [] [("_Printer__lines", .ok (listV [st "a", st "b"]))]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
