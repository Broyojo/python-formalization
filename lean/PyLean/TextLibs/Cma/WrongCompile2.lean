import PyLean.TextLibs.Cma.WrongCompile

/-! Lib/compileall.py: wrong functions that the laws of Cma/Compile.lean and Cma/Main.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cmaOneFile_wrong3 : ¬Law CmaOneFile (fun a => cmaOneFile { a with force := some (.bool true) }) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong4 : ¬Law CmaOneFile (fun a => cmaOneFile { a with legacy := some (.bool true) }) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong5 : ¬Law CmaOneFile (fun a => sk "set" (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA cmW
/-- The time is not cut to 32 bits. -/
theorem cmaOneFile_wrong6 : ¬Law CmaOneFile (fun a => argF "struct.pack" (fun l => l.take 3 ++ [.int 4294967301]) (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong7 : ¬Law CmaOneFile (fun a => argM "read" (fun _ => []) (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong8 : ¬Law CmaOneFile (fun a => argK "importlib.util.cache_from_source" (fun _ => []) (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA cmW
/-- An error is printed and not raised. -/
theorem cmaOneFile_wrong9 : ¬Law CmaOneFile (fun a => argF "py_compile.compile" (·.take 3) (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong10 : ¬Law CmaOneFile (fun a => nk "py_compile.compile" (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong11 : ¬Law CmaOneFile (fun a => return .bool true) := refutedBy cmaOneFile_iff cmA (cmW [("py_compile.compile", [oops "PyCompileError"])])
theorem cmaOneFile_wrong12 : ¬Law CmaOneFile (fun a => nk "encode" (cmaOneFile a)) := refutedBy cmaOneFile_iff cmA (cmW [("py_compile.compile", [oops "PyCompileError"])])
theorem cmaOneFile_wrong13 : ¬Law CmaOneFile (fun a => hear "py_compile.compile" (o 9) (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with quiet := some (.int 2) }) (cmW [("py_compile.compile", [oops "SyntaxError"])])
theorem cmaOneFile_wrong14 : ¬Law CmaOneFile (fun a => return .bool true) := refutedBy cmaOneFile_iff ({ cmA with quiet := some (.int 1) }) (cmW [("py_compile.compile", [.ok (.int 0)])])
theorem cmaOneFile_wrong15 : ¬Law CmaOneFile (fun a => sk "os.link" (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with dupes := some (.bool true) }) cmW
theorem cmaOneFile_wrong16 : ¬Law CmaOneFile (fun a => argF "os.link" (·.reverse) (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with dupes := some (.bool true) }) cmW
theorem cmaOneFile_wrong17 : ¬Law CmaOneFile (fun a => nk "filecmp.cmp" (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with dupes := some (.bool true) }) cmW
theorem cmaOneFile_wrong18 : ¬Law CmaOneFile (fun a => passL "ValueError" (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with dupes := some (.bool true) }) (cmW [("sorted", [.ok (V.list [.int 0])])])
theorem cmaOneFile_wrong19 : ¬Law CmaOneFile (fun a => cmaOneFile { a with rx := none }) := refutedBy cmaOneFile_iff ({ cmA with rx := some (.obj 50) }) cmW
theorem cmaOneFile_wrong20 : ¬Law CmaOneFile (fun a => cmaOneFile { a with limit := none }) := refutedBy cmaOneFile_iff ({ cmA with limit := some (st "/d") }) (cmW [("os.path.islink", [yes])])
theorem cmaOneFile_wrong21 : ¬Law CmaOneFile (fun a => cmaOneFile { a with stripdir := some (st "/e") }) := refutedBy cmaOneFile_iff ({ cmA with stripdir := some (st "/d") }) cmW
theorem cmaOneFile_wrong22 : ¬Law CmaOneFile (fun a => passL "UnboundLocalError" (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with force := some (.bool true) }) (cmW [("sorted", [.ok (V.list [])])])
theorem cmaOneFile_wrong23 : ¬Law CmaOneFile (fun a => hear "os.path.join" (.ok (st "/p/x")) (cmaOneFile a)) := refutedBy cmaOneFile_iff ({ cmA with prependdir := some (st "/p") }) cmW
theorem cmaPaths_wrong1 : ¬Law CmaPaths (fun a => cmaPaths { a with skip := some (.int 0) }) := refutedBy cmaPaths_iff cmP cmW
theorem cmaPaths_wrong2 : ¬Law CmaPaths (fun a => cmaPaths { a with maxlevels := some (.int 10) }) := refutedBy cmaPaths_iff cmP cmW
theorem cmaPaths_wrong3 : ¬Law CmaPaths (fun a => cmaPaths { a with quiet := some (.int 2) }) := refutedBy cmaPaths_iff cmP cmW
theorem cmaPaths_wrong4 : ¬Law CmaPaths (fun a => argF "compile_dir" (·.take 2) (cmaPaths a)) := refutedBy cmaPaths_iff cmP cmW
theorem cmaPaths_wrong5 : ¬Law CmaPaths (fun a => nk "compile_dir" (cmaPaths a)) := refutedBy cmaPaths_iff cmP cmW
theorem cmaPaths_wrong6 : ¬Law CmaPaths (fun a => return .bool true) := refutedBy cmaPaths_iff cmP (cmW [("compile_dir", [no])])
theorem cmaPaths_wrong7 : ¬Law CmaPaths (fun a => argF "print" (fun _ => [st "Skipping current directory."]) (cmaPaths a)) := refutedBy cmaPaths_iff cmP cmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
