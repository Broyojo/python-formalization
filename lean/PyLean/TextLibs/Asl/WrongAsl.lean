import PyLean.TextLibs.Asl.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/_apple_support.py: wrong functions that the laws of Asl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- sys.stderr is one object the first time and another one later. -/
def aslW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("stderr", o 20), ("errors", .ok (st "strict")), ("buffer", o 21), ("level", .ok (.str (cs "x"))), ("log_write", o 22)]) (r ++ [("SystemLog", [o 30, o 31]), ("LogStream", [o 32]), ("super().write", [.ok (.int 1)]), ("memoryview", [o 33]), ("bytes", [.ok (bytesV [0, 65])])])
def aslKinds : Kinds := { name := fun _ => cs "Path", base := fun n => if n = 7 then some (.str (cs "a")) else none }
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
