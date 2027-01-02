import PyLean.TextLibs.Asc.WrongAsc

/-! Lib/curses/ascii.py: wrong functions that the laws of Asc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ascUnctrl_wrong4 : ¬Law (AscUnctrl) (fun a => ascChr a) := refutedBy ascUnctrl_iff (.int 1) acW
/-- The same for each control character -/
theorem ascUnctrl_wrong5 : ¬Law (AscUnctrl) (fun a => return st "^@") := refutedBy ascUnctrl_iff (.int 1) acW
theorem ascUnctrl_wrong6 : ¬Law (AscUnctrl) (fun a => return st "!") := refutedBy ascUnctrl_iff (.int 255) acW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
