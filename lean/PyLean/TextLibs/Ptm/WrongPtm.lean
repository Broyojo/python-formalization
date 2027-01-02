import PyLean.TextLibs.Ptm.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/pty.py: wrong functions that the laws of Ptm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The descriptors are 3 and 4, and the process is 77. -/
def ptmW (r : List (String × List A) := []) : World := slW [] (r ++ [("os.openpty", [.ok (V.list [.int 3, .int 4])]), ("openpty", [.ok (V.list [.int 3, .int 4])]), ("_open_terminal", [.ok (V.list [.int 3, st "/dev/ttyp0"])]), ("os.forkpty", [.ok (V.list [.int 77, .int 3])]), ("os.fork", [.ok (.int 77)]), ("fork", [.ok (V.list [.int 77, .int 3])]), ("os.open", [.ok (.int 4)]), ("import", [o 30, .ok (.int 9)]),
  ("os.read", [.ok (bytesV [65])]), ("os.write", [.ok (.int 1)]), ("os.get_blocking", [.ok (.bool false)]), ("waitpid", [.ok (V.list [.int 77, .int 256])]), ("tcgetattr", [o 31]), ("select", [.ok (V.list [V.list [.int 0, .int 3], V.list [], V.list []]), .ok (V.list [V.list [.int 3], V.list [.int 1, .int 3], V.list []])]), ("", [.ok (bytesV [66]), .ok (bytesV [67]), .ok (bytesV [])])])
def ptmOldW (r : List (String × List A) := []) : World := ptmW (r ++ [("os.openpty", [oops "AttributeError"]), ("os.forkpty", [oops "OSError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
