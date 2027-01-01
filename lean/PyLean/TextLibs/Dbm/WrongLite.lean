import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/dbm/sqlite3.py and Lib/dbm/__init__.py: wrong functions that the laws of Dbm/Sqlite.lean and Dbm/Which.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def sqE (c : String) : A := oops c (["DatabaseError", "Error"].filter (· ≠ c)) "disk"
def dlW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("_cx", o 60), ("rowcount", .ok (.int 1))])
  (r ++ [("hasattr", [no]), ("os.fsdecode", [.ok (st "/x")]), ("Path", [o 61, o 62]), ("absolute", [o 63]), ("as_uri", [.ok (st "file:///a//b")]), ("_normalize_uri", [.ok (st "file:/x")]), ("sqlite3.connect", [o 64]), ("execute", [o 65]), ("closing", [o 66]), ("_execute", [o 67]), ("with", [o 68]),
  ("fetchone", [.ok (V.list [.int 5])]), ("iter", [o 69]), ("next", [.ok (V.list [bz "a"]), .ok (V.list [bz "b"]), oops "StopIteration"]), ("MutableMapping.keys", [.ok (V.list [bz "a", bz "b"])]), ("_Database", [o 70]), ("len", [.ok (.int 2)])])
def dlA (f : String) : DmsMakeBy := ⟨me1, .obj 5, st f, .int 420⟩
def dlX : DmsExecBy := ⟨me1, [st "SELECT", V.list [.int 1]], []⟩

/-! ### Lib/dbm/__init__.py -/
/-- The modules are loaded: 80 is the first one, and _modules is 81. -/
def dwS (d : V := .obj 80) (n : V := .obj 82) : S := S.put { attrs := fun _ => none } [(cs "dbm._defaultmod", d), (cs "dbm._modules", .obj 81), (cs "dbm.ndbm", n)]
def dwW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("st_size", .ok (.int 5))])
  (r ++ [("__import__", [oops "ImportError", o 90, o 91]), ("whichdb", [.ok (st "dbm.dumb")]), ("in", [yes]), ("[]", [o 83]), ("open", [o 84]), ("os.fsencode", [.ok (bz "/x")]), ("io.open", [oops "FileNotFoundError" ["OSError"]]), ("os.stat", [oops "FileNotFoundError" ["OSError"]]), ("with", [o 85]), ("read", [.ok (bz "'")])])
def dwO : DmwOpenBy := ⟨st "/x", none, none⟩
def dwN : List String := ["dbm._defaultmod", "dbm._modules", "dbm.ndbm"]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
