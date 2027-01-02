import PyLean.TextLibs.Sbi.WrongSbi

/-! Lib/_sitebuiltins.py: wrong functions that the laws of Sbi/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The text is given as well. -/
theorem sbiCall_wrong4 : ¬Law (SbiCall) (fun a => (do let _ ← sbiCall a; sbiShow a)) := refutedBy sbiCall_iff (.obj 5) sbiFull
/-- The pager of pydoc is not tried. -/
theorem sbiCall_wrong5 : ¬Law (SbiCall) (fun a => (do let _ ← fn "import" [st "_pyrepl.pager", st "get_pager"]; return .none)) := refutedBy sbiCall_iff (.obj 5) (sbiW [("import", [oops "ModuleNotFoundError" ["ImportError"], o 21])] [("_Printer__lines", .ok (listV [st "a"]))])
theorem sbiHelper_wrong1 : ¬Law (SbiHelper) (fun a => return st "Type help() for interactive help.") := refutedBy sbiHelper_iff (.obj 5) sbiW
theorem sbiHelper_wrong2 : ¬Law (SbiHelper) (fun a => return st "Type help() for interactive help, or help(object) for help about object") := refutedBy sbiHelper_iff (.obj 5) sbiW
/-- The help starts. -/
theorem sbiHelper_wrong3 : ¬Law (SbiHelper) (fun a => (do let _ ← fn "pydoc.help" []; return st "Type help() for interactive help, or help(object) for help about object.")) := refutedBy sbiHelper_iff (.obj 5) sbiW
theorem sbiHelp_wrong1 : ¬Law (SbiHelp) (fun a => sbiHelp ([], a.2)) := refutedBy sbiHelp_iff ([st "x"], [(cs "k", .int 1)]) sbiW
theorem sbiHelp_wrong2 : ¬Law (SbiHelp) (fun a => sbiHelp (a.1, [])) := refutedBy sbiHelp_iff ([st "x"], [(cs "k", .int 1)]) sbiW
/-- The answer is lost. -/
theorem sbiHelp_wrong3 : ¬Law (SbiHelp) (fun a => (do let _ ← sbiHelp a; return .none)) := refutedBy sbiHelp_iff ([st "x"], [(cs "k", .int 1)]) sbiW
theorem sbiHelp_wrong4 : ¬Law (SbiHelp) (fun a => (do let r ← fn "pydoc.help" [V.list a.1] a.2; return r)) := refutedBy sbiHelp_iff ([st "x"], [(cs "k", .int 1)]) sbiW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
