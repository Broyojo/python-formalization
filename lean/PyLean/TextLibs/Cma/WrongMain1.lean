import PyLean.TextLibs.Cma.WrongMain

/-! Lib/compileall.py: wrong functions that the laws of Cma/Main.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cmaMain_wrong1 : ¬Law CmaMain (fun a => nk "ArgumentParser" (cmaMain a)) := refutedBy cmaMain_iff () cnE
theorem cmaMain_wrong2 : ¬Law CmaMain (fun a => argK "add_argument" (·.dropLast) (cmaMain a)) := refutedBy cmaMain_iff () cnE
theorem cmaMain_wrong3 : ¬Law CmaMain (fun a => argF "import" (fun _ => [st "optparse"]) (cmaMain a)) := refutedBy cmaMain_iff () cnE
theorem cmaMain_wrong4 : ¬Law CmaMain (fun a => passL "MemoryError" (cmaMain a)) := refutedBy cmaMain_iff () cnE
theorem cmaMain_wrong5 : ¬Law CmaMain (fun a => argM "add_argument" (fun _ => [st "-r"]) (cmaMain a)) := refutedBy cmaMain_iff () cnE
theorem cmaRx_wrong1 : ¬Law CmaRx (fun a => return .none) := refutedBy cmaRx_iff (.obj 43) (cnW [("rx", .ok (st "a"))])
theorem cmaRx_wrong2 : ¬Law CmaRx (fun a => ns "rx" (cmaRx a)) := refutedBy cmaRx_iff (.obj 43) (cnW [("rx", .ok (st "a"))])
theorem cmaRx_wrong3 : ¬Law CmaRx (fun a => argF "import" (fun _ => [st "fnmatch"]) (cmaRx a)) := refutedBy cmaRx_iff (.obj 43) (cnW [("rx", .ok (st "a"))])
theorem cmaLim_wrong1 : ¬Law CmaLim (fun a => return .none) := refutedBy cmaLim_iff (.obj 43) (cnW [("limit_sl_dest", .ok (st ""))])
theorem cmaLim_wrong2 : ¬Law CmaLim (fun a => setTo "limit_sl_dest" (st ".") (cmaLim a)) := refutedBy cmaLim_iff (.obj 43) (cnW [("limit_sl_dest", .ok (st ""))])
theorem cmaLim_wrong3 : ¬Law CmaLim (fun a => do let _ ← sets a "limit_sl_dest" .none; return V.none) := refutedBy cmaLim_iff (.obj 43) (cnW [("limit_sl_dest", .ok (st "/"))])
theorem cmaDeep_wrong1 : ¬Law CmaDeep (fun a => rd a "maxlevels") := refutedBy cmaDeep_iff (.obj 43) (cnW [("recursion", .ok (.int 0)), ("maxlevels", .ok (.int 9))])
theorem cmaDeep_wrong2 : ¬Law CmaDeep (fun a => do let r ← rd a "recursion"; let b ← lift (truthM r); if b then return r else rd a "maxlevels") := refutedBy cmaDeep_iff (.obj 43) (cnW [("recursion", .ok (.int 0)), ("maxlevels", .ok (.int 9))])
theorem cmaDeep_wrong3 : ¬Law CmaDeep (fun a => rd a "recursion") := refutedBy cmaDeep_iff (.obj 43) (cnW [("maxlevels", .ok (.int 9))])
theorem cmaOptLevels_wrong1 : ¬Law CmaOptLevels (fun a => return .none) := refutedBy cmaOptLevels_iff (.obj 43) cnW
theorem cmaOptLevels_wrong2 : ¬Law CmaOptLevels (fun a => setTo "opt_levels" (V.list [.int 0]) (cmaOptLevels a)) := refutedBy cmaOptLevels_iff (.obj 43) cnW
theorem cmaOptLevels_wrong3 : ¬Law CmaOptLevels (fun a => setTo "opt_levels" (.int (-1)) (cmaOptLevels a)) := refutedBy cmaOptLevels_iff (.obj 43) cnW
theorem cmaNamedOf_wrong1 : ¬Law (fun (a : V × V) => CmaNamed a.1 a.2) (fun a => return .none) := refutedBy (fun {a w s y} => cmaNamed_iff) (.obj 43, .obj 40) (cnW [("flist", .ok (st "/l"))])
theorem cmaNamedOf_wrong2 : ¬Law (fun (a : V × V) => CmaNamed a.1 a.2) (fun a => nk "io.open" (cmaNamed a.1 a.2)) := refutedBy (fun {a w s y} => cmaNamed_iff) (.obj 43, .obj 40) (cnW [("flist", .ok (st "/l"))])
theorem cmaNamedOf_wrong3 : ¬Law (fun (a : V × V) => CmaNamed a.1 a.2) (fun a => argF "io.open" (fun _ => [st "-"]) (cmaNamed a.1 a.2)) := refutedBy (fun {a w s y} => cmaNamed_iff) (.obj 43, .obj 40) (cnW [("flist", .ok (st "/l"))])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
