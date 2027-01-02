import PyLean.TextLibs.Tmm.WrongTmm

/-! Lib/timeit.py, main(): wrong functions that the laws of Tmm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The unit that is asked for is not used. -/
theorem tmmRun_wrong19 : ¬Law (TmmRunL) (fun a => argF "print" (fun _ => [st "2 loops, best of 5: 500 msec per loop"]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmW [] [("unit", .ok (st "sec"))])
/-- The time of the process is not taken. -/
theorem tmmRun_wrong20 : ¬Law (TmmRunL) (fun a => argF "Timer" (fun l => l.take 2 ++ [tmtTimer]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmW [] [("process", yes)])
/-- _wrap_timer is not used. -/
theorem tmmRun_wrong21 : ¬Law (TmmRunL) (fun a => tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 .none) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .obj 7) tmmW
theorem tmmRun_wrong22 : ¬Law (TmmRunL) (fun a => passL "ZeroDivisionError" (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) (tmmAuto [("autorange", [.ok (V.list [.int 0, .none])])])
/-- There is no plural. -/
theorem tmmSay_wrong1 : ¬Law (TmmSayL) (fun a => argF "print" (fun _ => [st "2 loop -> 1 sec"]) (tmmSay a.1 a.2.1 a.2.2)) := refutedBy tmmSay_iff (⟨.obj 20, st "", 3⟩, 2, F64.ofInt 1) tmmW
theorem tmmSay_wrong2 : ¬Law (TmmSayL) (fun a => sk "print" (tmmSay a.1 a.2.1 a.2.2)) := refutedBy tmmSay_iff (⟨.obj 20, st "", 3⟩, 2, F64.ofInt 1) tmmW
theorem tmmSay_wrong3 : ¬Law (TmmSayL) (fun a => argF "print" (fun _ => [st "2 loops -> 1 secs"]) (tmmSay a.1 a.2.1 a.2.2)) := refutedBy tmmSay_iff (⟨.obj 20, st "", 3⟩, 2, F64.ofInt 1) tmmW
theorem tmmSay_wrong4 : ¬Law (TmmSayL) (fun a => (do let _ ← tmmSay a.1 a.2.1 a.2.2; return .int 2)) := refutedBy tmmSay_iff (⟨.obj 20, st "", 3⟩, 2, F64.ofInt 1) tmmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
