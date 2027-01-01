import PyLean.TextLibs.Cma.WrongMain

/-! Lib/compileall.py: wrong functions that the laws of Cma/Main.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cmaNamedOf_wrong4 : ¬Law (fun (a : V × V) => CmaNamed a.1 a.2) (fun a => return V.bool true) := refutedBy (fun {a w s y} => cmaNamed_iff) (.obj 43, .obj 40) (cnW [("flist", .ok (st "/l"))] [("io.open", [ose])])
theorem cmaNamedOf_wrong5 : ¬Law (fun (a : V × V) => CmaNamed a.1 a.2) (fun a => sk "print" (cmaNamed a.1 a.2)) := refutedBy (fun {a w s y} => cmaNamed_iff) (.obj 43, .obj 40) (cnW [("flist", .ok (st "/l"))] [("io.open", [ose])])
theorem cmaNamedOf_wrong6 : ¬Law (fun (a : V × V) => CmaNamed a.1 a.2) (fun a => passL "ValueError" (cmaNamed a.1 a.2)) := refutedBy (fun {a w s y} => cmaNamed_iff) (.obj 43, .obj 40) (cnW [("flist", .ok (st "/l"))] [("io.open", [oops "ValueError"])])
theorem cmaStartOf_wrong1 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => nk "compile_file" (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [("ddir", .ok (st "/d"))])
theorem cmaStartOf_wrong2 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => argF "compile_file" (·.take 5) (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [("ddir", .ok (st "/d"))])
theorem cmaStartOf_wrong3 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => hear "compile_file" yes (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [] [("compile_file", [no])])
theorem cmaStartOf_wrong4 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => argF "compile_dir" (fun l => l.take 1 ++ [V.none] ++ l.drop 2) (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [] [("os.path.isfile", [no])])
theorem cmaStartOf_wrong5 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => nk "compile_dir" (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [] [("os.path.isfile", [no])])
theorem cmaStartOf_wrong6 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => nk "compile_path" (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, V.list [], .int 3) cnW
/-- With the "-" -/
theorem cmaStartOf_wrong7 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => argF "[]" (fun l => l.take 1 ++ [st "CHECKED-HASH"]) (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [("invalidation_mode", .ok (st "checked-hash"))])
theorem cmaStartOf_wrong8 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => return .bool false) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [] [("compile_file", [cmK])])
theorem cmaStartOf_wrong9 : ¬Law (fun (a : V × V × V) => CmaStart a.1 a.2.1 a.2.2) (fun a => passL "ZeroDivisionError" (cmaStart a.1 a.2.1 a.2.2)) := refutedBy (fun {a w s y} => cmaStart_iff) (.obj 43, .obj 40, .int 3) (cnW [] [("compile_file", [oops "ZeroDivisionError"])])
theorem cmaBoth_wrong1 : ¬Law (CmaBoth) (fun a => return false) := refutedBy cmaBoth_iff (.obj 43) (cnW [("ddir", .ok (st "")), ("prependdir", .ok (st "/p"))])
theorem cmaBoth_wrong2 : ¬Law (CmaBoth) (fun a => do let d ← flagL a "ddir"; if d then cmaBoth a else return false) := refutedBy cmaBoth_iff (.obj 43) (cnW [("ddir", .ok (st "")), ("prependdir", .ok (st "/p"))])
theorem cmaBoth_wrong3 : ¬Law (CmaBoth) (fun a => do let _ ← rd a "ddir"; let v ← rd a "stripdir"; return !decide (v = V.none)) := refutedBy cmaBoth_iff (.obj 43) (cnW [("ddir", .ok (st "")), ("prependdir", .ok (st "/p"))])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
