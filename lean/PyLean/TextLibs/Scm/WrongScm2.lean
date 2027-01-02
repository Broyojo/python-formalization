import PyLean.TextLibs.Scm.WrongScm

/-! Lib/sysconfig/__main__.py: wrong functions that the laws of Scm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem scmMain_wrong1 : ¬Law (ScmMain) (fun a => sk "get_default_scheme" (scmMain a)) := refutedBy scmMain_iff () scmW
/-- Both parts have the same title. -/
theorem scmMain_wrong2 : ¬Law (ScmMain) (fun a => argF "_print_dict" (fun l => [st "Paths"] ++ l.drop 1) (scmMain a)) := refutedBy scmMain_iff () scmW
theorem scmMain_wrong3 : ¬Law (ScmMain) (fun a => fn "_generate_posix_vars") := refutedBy scmMain_iff () scmW
/-- All is shown too. -/
theorem scmMain_wrong4 : ¬Law (ScmMain) (fun a => (do let r ← fn "_generate_posix_vars"; let _ := r; scmMain a)) := refutedBy scmMain_iff () (scmW [] [("argv", .ok (listV [st "x", st "--generate-posix-vars"]))])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
