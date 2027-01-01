import PyLean.TextLibs.Cma.WrongCompile

/-! Lib/compileall.py: wrong functions that the laws of Cma/Compile.lean and Cma/Main.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cmaWalk_wrong1 : ¬Law CmaWalk (fun a => cmaWalk { a with quiet := some (.int 1) }) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong2 : ¬Law CmaWalk (fun a => cmaWalk { a with quiet := some (.int 2) }) := refutedBy cmaWalk_iff cmD (cmW [("os.listdir", [ose])])
theorem cmaWalk_wrong3 : ¬Law CmaWalk (fun a => sk "sort" (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
/-- The level does not go down. -/
theorem cmaWalk_wrong4 : ¬Law CmaWalk (fun a => argK "_walk_dir" (fun k => (cs "maxlevels", .int 1) :: k.drop 1) (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong5 : ¬Law CmaWalk (fun a => sk "yield from" (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong6 : ¬Law CmaWalk (fun a => sk "yield" (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong7 : ¬Law CmaWalk (fun a => cmaWalk { a with maxlevels := .int 0 }) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong8 : ¬Law CmaWalk (fun a => hear "os.path.islink" yes (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong9 : ¬Law CmaWalk (fun a => hear "next" (oops "StopIteration") (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong10 : ¬Law CmaWalk (fun a => argF "print" (fun _ => [st "Listing /d..."]) (cmaWalk a)) := refutedBy cmaWalk_iff cmD cmB
theorem cmaWalk_wrong11 : ¬Law CmaWalk (fun a => cmaTurns a) := refutedBy cmaWalk_iff cmD (cmW [("yield", [oops "StopIteration"])])
/-- The default of the old versions -/
theorem cmaDirs_wrong1 : ¬Law CmaDirs (fun a => cmaDirs { a with maxlevels := some (.int 10) }) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong2 : ¬Law CmaDirs (fun a => cmaDirs { a with quiet := some (.int 1) }) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong3 : ¬Law CmaDirs (fun a => cmaDirs { a with optimize := some (.int 0) }) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong4 : ¬Law CmaDirs (fun a => cmaDirs { a with force := some (.bool true) }) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong5 : ¬Law CmaDirs (fun a => nk "compile_file" (cmaDirs a)) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong6 : ¬Law CmaDirs (fun a => argF "compile_file" (·.take 7) (cmaDirs a)) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong7 : ¬Law CmaDirs (fun a => cmaDirs { a with workers := some (.int 0) }) := refutedBy cmaDirs_iff cmA cmF
theorem cmaDirs_wrong8 : ¬Law CmaDirs (fun a => return .bool true) := refutedBy cmaDirs_iff cmA (cmW [("next", [.ok (st "/d/a.py"), oops "StopIteration"]), ("compile_file", [no])])
theorem cmaDirs_wrong9 : ¬Law CmaDirs (fun a => cmaDirs { a with ddir := none }) := refutedBy cmaDirs_iff ({ cmA with ddir := some (st "/z") }) cmF
theorem cmaDirs_wrong10 : ¬Law CmaDirs (fun a => passL "ValueError" (cmaDirs a)) := refutedBy cmaDirs_iff ({ cmA with ddir := some (st "/z"), stripdir := some (st "/s") }) cmF
theorem cmaDirs_wrong11 : ¬Law CmaDirs (fun a => passL "ValueError" (cmaDirs a)) := refutedBy cmaDirs_iff ({ cmA with workers := some (.int (-1)) }) cmF
theorem cmaDirs_wrong12 : ¬Law CmaDirs (fun a => argM "map" (·.take 1) (cmaDirs a)) := refutedBy cmaDirs_iff ({ cmA with workers := some (.int 2) }) cmF
/-- No file is a ValueError. -/
theorem cmaDirs_wrong13 : ¬Law CmaDirs (fun a => nk "min" (cmaDirs a)) := refutedBy cmaDirs_iff ({ cmA with workers := some (.int 2) }) cmF
theorem cmaDirs_wrong14 : ¬Law CmaDirs (fun a => argM "get_context" (fun _ => [st "spawn"]) (cmaDirs a)) := refutedBy cmaDirs_iff ({ cmA with workers := some (.int 2) }) cmF
theorem cmaDirs_wrong15 : ¬Law CmaDirs (fun a => passL "NotImplementedError" (cmaDirs a)) := refutedBy cmaDirs_iff ({ cmA with workers := some (.int 2) }) (cmW [("import", [oops "NotImplementedError"])])
theorem cmaOneFile_wrong1 : ¬Law CmaOneFile (fun a => cmaOneFile { a with quiet := some (.int 1) }) := refutedBy cmaOneFile_iff cmA cmW
theorem cmaOneFile_wrong2 : ¬Law CmaOneFile (fun a => cmaOneFile { a with optimize := some (.int 0) }) := refutedBy cmaOneFile_iff cmA cmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
