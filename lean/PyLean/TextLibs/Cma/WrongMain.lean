import PyLean.TextLibs.Cma.WrongCompile

/-! Lib/compileall.py: wrong functions that the laws of Cma/Main.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- args, the answer of the command line, is .obj 43: names is the list of names, and each thing that is not named here has its default. -/
def cnW (x : List (String × A) := []) (r : List (String × List A) := []) : World := slW (x ++ [("compile_dest", o 40), ("rx", nn), ("limit_sl_dest", nn), ("recursion", nn), ("maxlevels", nn), ("opt_levels", nn), ("hardlink_dupes", no), ("ddir", nn), ("stripdir", nn), ("prependdir", nn), ("flist", nn), ("quiet", .ok (.int 0)), ("invalidation_mode", nn), ("force", no), ("legacy", no), ("workers", .ok (.int 1))])
  (r ++ [("import", [o 41]), ("ArgumentParser", [o 42]), ("parse_args", [o 43]), ("iter", [o 44]), ("next", [.ok (st "a.py"), oops "StopIteration"]), ("os.path.isfile", [yes]), ("compile_file", [yes]), ("compile_dir", [yes]), ("compile_path", [yes]), ("io.open", [o 45]), ("with", [o 46]), ("len", [.ok (.int 1)]), ("compile", [o 47]), ("replace", [o 48]), ("upper", [.ok (st "TIMESTAMP")]), ("[]", [o 49])])
/-- KeyboardInterrupt, which is no Exception -/
def cmK : A := .error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
/-- add_argument() raises. -/
def cnE : World := cnW [] [("add_argument", [oops "MemoryError"])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
