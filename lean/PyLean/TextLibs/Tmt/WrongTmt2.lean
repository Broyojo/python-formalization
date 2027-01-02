import PyLean.TextLibs.Tmt.WrongTmt

/-! Lib/timeit.py: wrong functions that the laws of Tmt/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The default of older versions -/
theorem tmtRepeat_wrong1 : ¬Law (TmtRepeat) (fun a => tmtRepeat (a.1, some (.int 3), none)) := refutedBy tmtRepeat_iff (.obj 5, none, none) tmtW
theorem tmtRepeat_wrong2 : ¬Law (TmtRepeat) (fun a => tmtRepeat (a.1, none, some (.int 1000))) := refutedBy tmtRepeat_iff (.obj 5, none, none) tmtW
theorem tmtRepeat_wrong3 : ¬Law (TmtRepeat) (fun a => tmtRepeat (a.1, a.2.2, a.2.1)) := refutedBy tmtRepeat_iff (.obj 5, some (.int 2), some (.int 3)) tmtW
theorem tmtRepeat_wrong4 : ¬Law (TmtRepeat) (fun a => tmtRepeat (a.1, some (.int 1), none)) := refutedBy tmtRepeat_iff (.obj 5, some (.int 0), none) tmtW
theorem tmtRepeat_wrong5 : ¬Law (TmtRepeat) (fun a => (do let _ ← tmtRepeat a; return .none)) := refutedBy tmtRepeat_iff (.obj 5, none, none) tmtW
/-- None is no error. -/
theorem tmtRepeat_wrong6 : ¬Law (TmtRepeat) (fun a => (do let _ ← lift (newM 0 (V.list [])); return V.list [])) := refutedBy tmtRepeat_iff (.obj 5, some (.none), none) tmtW
theorem tmtAuto_wrong1 : ¬Law (TmtAuto) (fun a => tmtAuto (a.1, none, some (.int 0))) := refutedBy tmtAuto_iff (.obj 5, none, none) tmtW
/-- The target is two seconds. -/
theorem tmtAuto_wrong2 : ¬Law (TmtAuto) (fun a => tmtAuto (a.1, none, some (.int 2))) := refutedBy tmtAuto_iff (.obj 5, none, none) tmtW
/-- The numbers are the powers of ten. -/
theorem tmtAuto_wrong3 : ¬Law (TmtAuto) (fun a => argM "timeit" (fun l => match l with | [.int 2] => [.int 10] | l => l) (tmtAuto a)) := refutedBy tmtAuto_iff (.obj 5, none, none) tmtW
theorem tmtAuto_wrong4 : ¬Law (TmtAuto) (fun a => (do let v ← tmtAuto a; return (v.members.getD []).getD 1 .none)) := refutedBy tmtAuto_iff (.obj 5, none, none) tmtW
/-- The callback is not called. -/
theorem tmtAuto_wrong5 : ¬Law (TmtAuto) (fun a => tmtAuto (a.1, none, none)) := refutedBy tmtAuto_iff (.obj 5, some (.obj 6), none) tmtW
/-- The callback is called once, at the end. -/
theorem tmtAuto_wrong6 : ¬Law (TmtAuto) (fun a => (do let v ← tmtAuto (a.1, none, none); let _ ← app (.obj 6) [v]; return v)) := refutedBy tmtAuto_iff (.obj 5, some (.obj 6), none) tmtW
theorem tmtCall_wrong1 : ¬Law (TmtCall) (fun a => tmtCall { a with number := some (.int 1000) }) := refutedBy tmtCall_iff (⟨none, none, none, none, none, none⟩) tmtW
theorem tmtCall_wrong2 : ¬Law (TmtCall) (fun a => tmtCall { a with stmt := a.setup, setup := a.stmt }) := refutedBy tmtCall_iff ⟨some (st "u"), some (st "v"), none, none, none, none⟩ tmtW
theorem tmtCall_wrong3 : ¬Law (TmtCall) (fun a => tmtCall { a with globals := none }) := refutedBy tmtCall_iff ⟨none, none, none, none, none, some (.obj 6)⟩ tmtW
theorem tmtCall_wrong4 : ¬Law (TmtCall) (fun a => tmtCall { a with timer := none }) := refutedBy tmtCall_iff ⟨none, none, some (.obj 6), none, none, none⟩ tmtW
theorem tmtCall_wrong5 : ¬Law (TmtCall) (fun a => (do let _ ← tmtCall a; return .none)) := refutedBy tmtCall_iff (⟨none, none, none, none, none, none⟩) tmtW
theorem tmtCalls_wrong1 : ¬Law (TmtCalls) (fun a => tmtCalls { a with times := some (.int 3) }) := refutedBy tmtCalls_iff (⟨none, none, none, none, none, none⟩) tmtW
theorem tmtCalls_wrong2 : ¬Law (TmtCalls) (fun a => tmtCalls { a with number := some (.int 1000) }) := refutedBy tmtCalls_iff (⟨none, none, none, none, none, none⟩) tmtW
theorem tmtCalls_wrong3 : ¬Law (TmtCalls) (fun a => tmtCalls { a with times := a.number, number := a.times }) := refutedBy tmtCalls_iff ⟨none, none, none, some (.int 2), some (.int 3), none⟩ tmtW
theorem tmtCalls_wrong4 : ¬Law (TmtCalls) (fun a => tmtCalls { a with globals := none }) := refutedBy tmtCalls_iff ⟨none, none, none, none, none, some (.obj 6)⟩ tmtW
/-- One number is given. -/
theorem tmtCalls_wrong5 : ¬Law (TmtCalls) (fun a => tmtCall a) := refutedBy tmtCalls_iff (⟨none, none, none, none, none, none⟩) tmtW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
