import PyLean.TextLibs.Tmm.WrongTmm

/-! Lib/timeit.py, main(): wrong functions that the laws of Tmm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The time of a run is not divided by the number of loops. -/
theorem tmmRun_wrong7 : ¬Law (TmmRunL) (fun a => argF "print" (fun _ => [st "2 loops, best of 5: 1 sec per loop"]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
theorem tmmRun_wrong8 : ¬Law (TmmRunL) (fun a => argF "print" (fun _ => [st "2 loops, best of 5: 1 sec per loop"]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmSlow
/-- Nothing is told. -/
theorem tmmRun_wrong9 : ¬Law (TmmRunL) (fun a => sk "print" (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
/-- Times that differ so much are not told. -/
theorem tmmRun_wrong10 : ¬Law (TmmRunL) (fun a => sk "warnings.warn_explicit" (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmSlow
theorem tmmRun_wrong11 : ¬Law (TmmRunL) (fun a => argF "warnings.warn_explicit" (fun l => l.take 1) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmSlow
/-- A failure of the timing is no exit code 1. -/
theorem tmmRun_wrong12 : ¬Law (TmmRunL) (fun a => (do let _ ← tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2; fail (valueX (cs "x")))) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmW [("repeat", [tmmBad])])
/-- It is not shown. -/
theorem tmmRun_wrong13 : ¬Law (TmmRunL) (fun a => sk "print_exc" (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmW [("repeat", [tmmBad])])
theorem tmmRun_wrong14 : ¬Law (TmmRunL) (fun a => nk "print_exc" (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmW [("repeat", [tmmBad])])
/-- A failure of the search for the number goes on. -/
theorem tmmRun_wrong15 : ¬Law (TmmRunL) (fun a => (do let _ ← tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2; fail (valueX (cs "x")))) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmAuto [("autorange", [tmmBad])])
/-- The target time is not handed on. -/
theorem tmmRun_wrong16 : ¬Law (TmmRunL) (fun a => argM "autorange" (fun l => l.take 1) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmAuto
/-- The callback is left out. -/
theorem tmmRun_wrong17 : ¬Law (TmmRunL) (fun a => argM "autorange" (fun l => .none :: l.drop 1) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmAuto [] [("verbose", .ok (.int 1))])
/-- Fewer runs than one are possible. -/
theorem tmmRun_wrong18 : ¬Law (TmmRunL) (fun a => argM "repeat" (fun _ => [.int 0, .int 2]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmW [] [("repeat", .ok (.int 0))])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
