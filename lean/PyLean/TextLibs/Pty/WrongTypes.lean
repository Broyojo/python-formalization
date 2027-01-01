import PyLean.TextLibs.Pty.Types
import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/pathlib/types.py: wrong functions that the laws of Pty/Types.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def itV (r : V) (i : Nat) : V := ((itemsU r).getD []).getD i .none
def duo (a b : String) : A := .ok (V.list [st a, st b])
/-- self is the path /a/b.tar.gz -/
def ptyW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("parser", o 10), ("name", .ok (st "b.tar.gz")), ("suffix", .ok (st ".gz")), ("stem", .ok (st "b.tar")), ("parents", .ok (V.list [.obj 70, .obj 71])), ("parts", .ok (V.list [st "/", st "a", st "b"])), ("info", o 11), ("sep", .ok (st "/")), ("altsep", nn)])
  (r ++ [("vfspath", [.ok (st "/a/b.tar.gz")]), ("split", [duo "/a" "b.tar.gz", duo "/" "a", duo "/" ""]), ("splitext", [duo "b.tar" ".gz", duo "b" ".tar", duo "b" ""]), ("with_segments", [o 20, o 21]), ("with_name", [o 22]), ("exists", [no]), ("iterdir", [o 30]), ("iter", [o 31, o 34]), ("next", [o 32, o 33, oops "StopIteration"]), ("==", [no]), ("in", [yes]),
  ("is_relative_to", [no, yes]), ("len", [.ok (.int 2)]), ("normcase", [.ok (st "Aa")]), ("_PathGlobber", [o 40]), ("compile", [o 41]), ("vfsopen", [o 42, o 43]), ("with", [o 44, o 45]), ("read", [.ok (bz "ab")]), ("write", [.ok (.int 2)]), ("text_encoding", [.ok (st "locale")]), ("selector", [o 46]), ("joinpath", [o 47, o 48, o 49]), ("is_dir", [yes, no]),
  ("yield", [.ok (V.list [st "d"])]), ("/", [o 50]), ("copy", [o 51]), ("repr", [.ok (st "P")]), ("memoryview", [o 52]), ("readlink", [o 53]), ("is_symlink", [yes])])
def ptR : PtyRelBy := ⟨me1, .obj 69, some (.bool true), cs "_PathParents"⟩
def ptT : PtyTextBy := ⟨me1, none, none, none⟩
def ptG : PtyGlobBy := ⟨me1, st "a/b.tar.gz", none⟩
/-- The pattern a/*.py -/
def ptQ : World := ptyW [("split", [duo "a" "*.py", duo "" "a", duo "" ""])]
def ptL : PtyWalkBy := ⟨me1, none, none, none⟩
/-- A directory with a directory and a file, and nothing below -/
def plW (r : List (String × List A) := []) : World := ptyW (r ++ [("next", [o 32, o 33, oops "StopIteration", oops "StopIteration", oops "StopIteration"]), ("yield", [.ok (V.list [st "d"]), .ok (V.list [])])])
def ptC : PtyCopyBy := ⟨me1, .obj 60, [(cs "follow_symlinks", .bool false)]⟩
def ptP : PtyPutBy := ⟨me1, st "ab", none, none, none, cs "C"⟩
def noIt : X := builtinX "NotImplementedError" ["RuntimeError"] []
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
