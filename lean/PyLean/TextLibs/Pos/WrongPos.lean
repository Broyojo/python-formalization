import PyLean.TextLibs.Pos.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/pathlib/_os.py: wrong functions that the laws of Pos/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Files, paths and system calls of the outside -/
def posW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("st_size", .ok (.int 5)), ("maxsize", .ok (.int 9223372036854775807)), ("FICLONE", .ok (.int 1074041865)), ("name", .ok (st "n")), ("__name__", .ok (st "C")), ("info", o 30), ("_file_id", o 31), ("parents", o 32)])
  (r ++ [("os.fstat", [o 20]), ("os.copy_file_range", [.ok (.int 5), .ok (.int 0)]), ("os.sendfile", [.ok (.int 5), .ok (.int 0)]), ("fileno", [.ok (.int 3), .ok (.int 4)]), ("read", [.ok (st "ab"), .ok (st "")]), ("errno", [.ok (.int 18)]), ("type", [o 40]), ("text_encoding", [.ok (st "locale")]), ("open", [o 41]), ("TextIOWrapper", [o 42]), ("==", [no]), ("in", [no]), ("", [.ok (.int 1)]), ("__open_reader__", [o 43]), ("__open_writer__", [o 44]), ("__open_updater__", [o 45]), ("__vfspath__", [.ok (st "/a"), .ok (st "/b")]), ("!=", [no])])
def posAll : PosHas := ⟨true, true, true, true⟩
/-- No copy by the system goes, each for a reason that is no matter. -/
def posNone : World := posW [("_ficlone", [oops "OSError"]), ("_fcopyfile", [oops "OSError"]), ("_copy_file_range", [oops "OSError"]), ("_sendfile", [oops "OSError"]), ("errno", [.ok (.int 18), .ok (.int 95), .ok (.int 18), .ok (.int 88)])]
/-- open() does not take the object. -/
def posNo : World := posW [("open", [oops "TypeError"])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
