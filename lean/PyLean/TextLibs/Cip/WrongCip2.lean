import PyLean.TextLibs.Cip.WrongCip

/-! Lib/concurrent/interpreters/_crossinterp.py: wrong functions that the laws of Cip/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cipFlag_wrong5 : ¬Law (CipFlag) (fun a => (do let _ ← cipFlag a; return .none)) := refutedBy cipFlag_iff (cls "UNBOUND") cipW
/-- The item is None. -/
theorem cipBack_wrong1 : ¬Law (fun a => CipBack a (.obj 9)) (fun a => return .none) := refutedBy cipBack_iff (.int 3) cipW
/-- A lost item is given as UNBOUND. -/
theorem cipBack_wrong2 : ¬Law (fun a => CipBack a (.obj 9)) (fun a => return cls "UNBOUND") := refutedBy cipBack_iff (.int 2) cipW
theorem cipBack_wrong3 : ¬Law (fun a => CipBack a (.obj 9)) (fun a => return cls "UNBOUND_REMOVE") := refutedBy cipBack_iff (.int 1) cipW
/-- An unknown flag counts as UNBOUND. -/
theorem cipBack_wrong4 : ¬Law (fun a => CipBack a (.obj 9)) (fun a => return cls "UNBOUND") := refutedBy cipBack_iff (.int 4) cipW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
