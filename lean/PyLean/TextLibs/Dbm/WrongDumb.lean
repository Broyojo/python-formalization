import PyLean.TextLibs.Dbm.Which
import PyLean.TextLibs.Tls.WrongText

/-! Lib/dbm/dumb.py: wrong functions that the laws of Dbm/Dumb.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def bz (t : String) : V := bytesV (cs t)
/-- self of a database that is open: the key that is looked for has its value at 512, 3 bytes long. -/
def dumW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("_os", o 10), ("_io", o 11), ("_index", o 12), ("_datfile", .ok (bz "d")), ("_bakfile", .ok (bz "b")), ("_dirfile", .ok (bz "r")), ("_mode", .ok (.int 420)), ("_modified", yes), ("_readonly", no)])
  (r ++ [("io.open", [o 20]), ("open", [o 20]), ("with", [o 21, o 22, o 23]), ("fsencode", [.ok (bz "/x")]), ("[]", [.ok (V.list [.int 512, .int 3]), .ok (V.list [.int 1024, .int 600])]), ("read", [.ok (bz "val"), .ok (bz "two")]), ("tell", [.ok (.int 513)]), ("in", [yes]), ("len", [.ok (.int 2)]), ("iter", [o 30]), ("next", [.ok (bz "a"), oops "StopIteration" []]),
  ("keys", [.ok (V.list [bz "a", bz "b"])]), ("items", [.ok (V.list [V.list [bz "a", V.list [.int 0, .int 1]]])]), ("sorted", [.ok (V.list [bz "a", bz "b"])]), ("_addval", [o 40]), ("_setval", [o 41]), ("ast.literal_eval", [.ok (V.list [st "k", V.list [.int 0, .int 4]])]), ("_Database", [o 50]), ("os.umask", [.ok (.int 18), .ok (.int 0)])])
def dbA : DmbMakeBy := ⟨me1, st "/x", .int 420, none⟩
def dbO : DmbOpenBy := ⟨st "/x", none, none⟩
/-- The file is not there. -/
def dbG : World := dumW [("io.open", [oops "FileNotFoundError" ["OSError"], o 20]), ("open", [oops "FileNotFoundError" ["OSError"], o 20])]
def dbG1 : World := dumW [("io.open", [oops "FileNotFoundError" ["OSError"], o 20]), ("open", [o 20])]
def dbC : World := dumW [] [("_index", nn)]
def dbR : World := dumW [] [("_readonly", yes)]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
