import PyLean.TextLibs.Cop.WrongCop

/-! Lib/codeop.py: wrong functions that the laws of Cop/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem copMake_wrong1 : ¬Law (CopMake) (fun a => sk "setattr" (copMake a)) := refutedBy copMake_iff (.obj 5) copW
theorem copMake_wrong2 : ¬Law (CopMake) (fun a => (do let c ← fn "Compile" []; let _ ← sets a "compile" c; return .none)) := refutedBy copMake_iff (.obj 5) copW
/-- The class is taken, and no object of it is made. -/
theorem copMake_wrong3 : ¬Law (CopMake) (fun a => (do let _ ← sets a "compiler" (cls "Compile"); return .none)) := refutedBy copMake_iff (.obj 5) copW
theorem copAsk_wrong1 : ¬Law (CopAsk) (fun a => copAsk { a with file := some (st "<string>") }) := refutedBy copAsk_iff (⟨.obj 5, st "x", none, none⟩) copW
theorem copAsk_wrong2 : ¬Law (CopAsk) (fun a => copAsk { a with symbol := some (st "exec") }) := refutedBy copAsk_iff (⟨.obj 5, st "x", none, none⟩) copW
/-- The features are not in force in the check. -/
theorem copAsk_wrong3 : ¬Law (CopAsk) (fun a => argK "_maybe_compile" (fun _ => [(cs "flags", .int 0)]) (copAsk a)) := refutedBy copAsk_iff (⟨.obj 5, st "x", none, none⟩) copW
/-- Nothing is remembered. -/
theorem copAsk_wrong4 : ¬Law (CopAsk) (fun a => argF "_maybe_compile" (fun l => cls "_compile" :: l.tail) (copAsk a)) := refutedBy copAsk_iff (⟨.obj 5, st "x", none, none⟩) copW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
