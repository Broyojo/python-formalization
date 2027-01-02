import PyLean.TextLibs.Scm.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/sysconfig/__main__.py: wrong functions that the laws of Scm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The makefile with these lines -/
def scmLines (l : List String) : List (String × List A) := [("readlines", [.ok (listV (l.map fun s => st s))])]
/-- A makefile of two lines, and answers for all that is asked. -/
def scmW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("argv", .ok (listV [st "x"])), ("modules", o 20)])
  (r ++ [("sys.getfilesystemencoding", [.ok (st "utf-8")]), ("open", [o 30, o 31, o 32, o 33]), ("with", [o 34, o 35, o 36, o 37]), ("with end", [.ok .none]), ("readlines", [.ok (listV [st "AB = $(CD)x\n", st "CD=1\n"])]), ("get_platform", [.ok (st "linux")]), ("get_python_version", [.ok (st "3.15")]), ("get_default_scheme", [.ok (st "posix")]), ("get_config_var", [.ok (st "1")]), ("get_paths", [o 40]), ("get_config_vars", [o 41]), ("_get_sysconfigdata_name", [.ok (st "_sysconfigdata_x")]), ("get_makefile_filename", [.ok (st "M")]), ("get_config_h_filename", [.ok (st "H")]),
  ("_parse_makefile", [.ok (dictOf [(st "LDSHARED", st "cc")])]), ("parse_config_h", [.ok (dictOf [(st "LDSHARED", st "cc"), (st "A", .int 1)])]), ("types.ModuleType", [o 42]), ("_get_pybuilddir", [.ok (st "b")]), ("os.path.join", [.ok (st "b/x")]), ("[]", [.ok (st "/bin"), .ok (st "/lib")]), ("_get_json_data_name", [.ok (st "v.json")]), ("strerror", [.ok (st "no")])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
