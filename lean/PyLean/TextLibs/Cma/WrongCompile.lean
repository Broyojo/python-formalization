import PyLean.TextLibs.Cma.Main
import PyLean.TextLibs.Dbm.WrongLite

/-! Lib/compileall.py: wrong functions that the laws of Cma/Compile.lean and Cma/Main.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def cmW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("cache_tag", .ok (st "cpython-315")), ("st_mtime", .ok (.int 7)), ("MAGIC_NUMBER", .ok (bz "m")), ("stdout", o 30), ("encoding", .ok (st "utf-8")), ("path", .ok (V.list [st "", st "/a", st "/b"])), ("parents", o 31)])
  (r ++ [("os.listdir", [o 20]), ("iter", [o 21]), ("next", [.ok (st "a.py"), .ok (st "__pycache__"), oops "StopIteration"]), ("os.path.join", [.ok (st "/d/a.py"), .ok (st "/d/b.py")]), ("os.path.isdir", [no]), ("os.path.islink", [no]), ("os.path.isfile", [yes]), ("os.path.basename", [.ok (st "a.py")]), ("os.fspath", [.ok (st "/d/a.py")]),
  ("_walk_dir", [o 22]), ("compile_file", [yes]), ("compile_dir", [yes]), ("compile_path", [yes]), ("set", [o 23]), ("sorted", [.ok (V.list [.int 0, .int 2])]), ("importlib.util.cache_from_source", [.ok (st "/c0"), .ok (st "/c2")]), ("os.stat", [o 24]), ("int", [.ok (.int 4294967301)]), ("struct.pack", [.ok (bz "ab")]), ("io.open", [o 25]), ("with", [o 26]), ("read", [.ok (bz "cd")]),
  ("py_compile.compile", [.ok (st "/c0"), .ok (st "/c2")]), ("filecmp.cmp", [yes]), ("import", [o 27, o 28, o 29]), ("", [nn, o 90]), ("min", [yes]), ("partial", [o 32]), ("map", [o 33]), ("sys.getrecursionlimit", [.ok (.int 1000)]), ("get_start_method", [.ok (st "fork")]), ("get_context", [o 34]), ("encode", [o 35]), ("decode", [.ok (st "msg")]), ("Path", [o 36, o 37]), ("resolve", [o 38, o 39]), ("in", [no])])
def cmD : CmaWalkBy := ⟨st "/d", .int 1, none⟩
/-- a.py and a directory below -/
def cmB : World := cmW [("os.path.isdir", [no, yes, yes]), ("next", [.ok (st "a.py"), .ok (st "e"), oops "StopIteration"])]
def cmA : CmaBy := ⟨.obj 5, none, none, none, none, none, none, none, none, none, none, none, none, none⟩
/-- A walk that gives one file -/
def cmF : World := cmW [("next", [.ok (st "/d/a.py"), oops "StopIteration"])]
def cmP : CmaPathBy := ⟨none, none, none, none, none, none, none⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
