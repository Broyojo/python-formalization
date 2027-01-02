import PyLean.TextLibs.Sgn.WrongSgn

/-! Lib/signal.py: wrong functions that the laws of Sgn/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The signal is looked up in Handlers. -/
theorem sgnWait_wrong2 : ¬Law (SgnWait) (fun a => argF "()" (fun l => sgnHandlers :: l.drop 1) (sgnWait a)) := refutedBy sgnWait_iff (.obj 2) ssgE
theorem sgnWait_wrong3 : ¬Law (SgnWait) (fun a => sgnGet a) := refutedBy sgnWait_iff (.obj 2) ssgE
theorem sgnWait_wrong4 : ¬Law (SgnWait) (fun a => andV .none (sgnWait a)) := refutedBy sgnWait_iff (.obj 2) ssgE
/-- The numbers are given. -/
theorem sgnMask_wrong1 : ¬Law ((fun a : V × V => SgnMask a.1 a.2)) (fun a => fn "_signal.pthread_sigmask" [a.1, a.2]) := refutedBy sgnMask_iff (.int 0, .obj 2) ssgW
/-- A StopIteration stays one. -/
theorem sgnMask_wrong2 : ¬Law ((fun a : V × V => SgnMask a.1 a.2)) (fun a => (do let r ← fn "_signal.pthread_sigmask" [a.1, a.2]; let l ← sgnAll r; let n ← lift (newM 0 (setOf l)); return n)) := refutedBy sgnMask_iff (.int 0, .obj 2) ssgStop
theorem sgnMask_wrong3 : ¬Law ((fun a : V × V => SgnMask a.1 a.2)) (fun a => (do let r ← fn "_signal.pthread_sigmask" [a.1, a.2]; let n ← lift (newM 0 (setOf [])); return n)) := refutedBy sgnMask_iff (.int 0, .obj 2) ssgW
theorem sgnMask_wrong4 : ¬Law ((fun a : V × V => SgnMask a.1 a.2)) (fun a => sgnMask a.2 a.1) := refutedBy sgnMask_iff (.int 0, .obj 2) ssgW
theorem sgnMask_wrong5 : ¬Law ((fun a : V × V => SgnMask a.1 a.2)) (fun a => (do let _ ← sgnMask a.1 a.2; return setOf [])) := refutedBy sgnMask_iff (.int 0, .obj 2) ssgW
theorem sgnPending_wrong1 : ¬Law (SgnPending) (fun a => sgnValid a) := refutedBy sgnPending_iff () ssgW
theorem sgnPending_wrong2 : ¬Law (SgnPending) (fun a => fn "_signal.sigpending" []) := refutedBy sgnPending_iff () ssgW
/-- The numbers are not looked up, and one is twice in the set. -/
theorem sgnPending_wrong3 : ¬Law (SgnPending) (fun a => (do let r ← fn "_signal.sigpending" []; let l ← lift (iterZ r); let n ← lift (newM 0 (setOf l)); return n)) := refutedBy sgnPending_iff () ssgW
theorem sgnPending_wrong4 : ¬Law (SgnPending) (fun a => passL "StopIteration" (sgnPending a)) := refutedBy sgnPending_iff () ssgStop
theorem sgnValid_wrong1 : ¬Law (SgnValid) (fun a => sgnPending a) := refutedBy sgnValid_iff () ssgW
theorem sgnValid_wrong2 : ¬Law (SgnValid) (fun a => fn "_signal.valid_signals" []) := refutedBy sgnValid_iff () ssgW
theorem sgnValid_wrong3 : ¬Law (SgnValid) (fun a => passL "StopIteration" (sgnValid a)) := refutedBy sgnValid_iff () ssgStop
theorem sgnValid_wrong4 : ¬Law (SgnValid) (fun a => andV (setOf []) (sgnValid a)) := refutedBy sgnValid_iff () ssgW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
