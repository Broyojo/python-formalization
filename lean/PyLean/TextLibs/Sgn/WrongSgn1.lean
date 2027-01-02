import PyLean.TextLibs.Sgn.WrongSgn

/-! Lib/signal.py: wrong functions that the laws of Sgn/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The number is always kept. -/
theorem sgnEnum_wrong1 : ¬Law ((fun a : V × V => SgnEnum a.1 a.2)) (fun a => return a.1) := refutedBy sgnEnum_iff (.int 7, .obj 3) ssgE
/-- What is no int is given to the class, too. -/
theorem sgnEnum_wrong2 : ¬Law ((fun a : V × V => SgnEnum a.1 a.2)) (fun a => app a.2 [a.1]) := refutedBy sgnEnum_iff (.obj 5, .obj 3) ssgE
/-- A number without a member is a ValueError. -/
theorem sgnEnum_wrong3 : ¬Law ((fun a : V × V => SgnEnum a.1 a.2)) (fun a => app a.2 [a.1]) := refutedBy sgnEnum_iff (.int 7, .obj 3) ssgW
/-- Another exception is handled. -/
theorem sgnEnum_wrong4 : ¬Law ((fun a : V × V => SgnEnum a.1 a.2)) (fun a => passL "TypeError" (sgnEnum a.1 a.2)) := refutedBy sgnEnum_iff (.int 7, .obj 3) (ssgW [("", [oops "TypeError"])])
theorem sgnEnum_wrong5 : ¬Law ((fun a : V × V => SgnEnum a.1 a.2)) (fun a => andV .none (sgnEnum a.1 a.2)) := refutedBy sgnEnum_iff (.int 7, .obj 3) ssgE
theorem sgnInt_wrong1 : ¬Law (SgnInt) (fun a => return a) := refutedBy sgnInt_iff (st "5") ssgW
/-- What is no number is a TypeError. -/
theorem sgnInt_wrong2 : ¬Law (SgnInt) (fun a => fn "int" [a]) := refutedBy sgnInt_iff (st "5") (ssgW [("int", [oops "TypeError"])])
theorem sgnInt_wrong3 : ¬Law (SgnInt) (fun a => fn "int" [a]) := refutedBy sgnInt_iff (st "5") (ssgW [("int", [oops "ValueError"])])
theorem sgnInt_wrong4 : ¬Law (SgnInt) (fun a => passL "OverflowError" (sgnInt a)) := refutedBy sgnInt_iff (st "5") (ssgW [("int", [oops "OverflowError"])])
/-- True is not made 1. -/
theorem sgnInt_wrong5 : ¬Law (SgnInt) (fun a => return a) := refutedBy sgnInt_iff (.bool true) ssgW
/-- The wrapped function is given back. -/
theorem sgnWraps_wrong1 : ¬Law ((fun a : V × V => SgnWraps a.1 a.2)) (fun a => andV a.1 (sgnWraps a.1 a.2)) := refutedBy sgnWraps_iff (.obj 5, .obj 6) ssgW
theorem sgnWraps_wrong2 : ¬Law ((fun a : V × V => SgnWraps a.1 a.2)) (fun a => ns "__doc__" (sgnWraps a.1 a.2)) := refutedBy sgnWraps_iff (.obj 5, .obj 6) ssgW
theorem sgnWraps_wrong3 : ¬Law ((fun a : V × V => SgnWraps a.1 a.2)) (fun a => setTo "__doc__" .none (sgnWraps a.1 a.2)) := refutedBy sgnWraps_iff (.obj 5, .obj 6) ssgW
theorem sgnWraps_wrong4 : ¬Law ((fun a : V × V => SgnWraps a.1 a.2)) (fun a => sgnWraps a.2 a.1) := refutedBy sgnWraps_iff (.obj 5, .obj 6) ssgW
theorem sgnSignal_wrong1 : ¬Law ((fun a : V × V => SgnSignal a.1 a.2)) (fun a => fn "_signal.signal" [.int 5, .obj 6]) := refutedBy sgnSignal_iff (st "5", .obj 6) ssgE
/-- The number is given as it is. -/
theorem sgnSignal_wrong2 : ¬Law ((fun a : V × V => SgnSignal a.1 a.2)) (fun a => argF "_signal.signal" (fun _ => [st "5", .obj 6]) (sgnSignal a.1 a.2)) := refutedBy sgnSignal_iff (st "5", .obj 6) ssgE
theorem sgnSignal_wrong3 : ¬Law ((fun a : V × V => SgnSignal a.1 a.2)) (fun a => sgnSignal a.2 a.1) := refutedBy sgnSignal_iff (st "5", .obj 6) ssgE
theorem sgnSignal_wrong4 : ¬Law ((fun a : V × V => SgnSignal a.1 a.2)) (fun a => (do let r ← sgnSignal a.1 a.2; sgnEnum r sgnSignals)) := refutedBy sgnSignal_iff (st "5", .obj 6) ssgW
/-- The answer is looked up in Signals. -/
theorem sgnSignal_wrong5 : ¬Law ((fun a : V × V => SgnSignal a.1 a.2)) (fun a => argF "()" (fun l => sgnSignals :: l.drop 1) (sgnSignal a.1 a.2)) := refutedBy sgnSignal_iff (st "5", .obj 6) ssgE
/-- The number of a handler is given. -/
theorem sgnGet_wrong1 : ¬Law (SgnGet) (fun a => fn "_signal.getsignal" [a]) := refutedBy sgnGet_iff (.int 2) ssgE
theorem sgnGet_wrong2 : ¬Law (SgnGet) (fun a => argF "()" (fun l => sgnSignals :: l.drop 1) (sgnGet a)) := refutedBy sgnGet_iff (.int 2) ssgE
theorem sgnGet_wrong3 : ¬Law (SgnGet) (fun a => sgnWait a) := refutedBy sgnGet_iff (.int 2) ssgE
theorem sgnGet_wrong4 : ¬Law (SgnGet) (fun a => fn "int" [a]) := refutedBy sgnGet_iff (st "5") ssgE
theorem sgnWait_wrong1 : ¬Law (SgnWait) (fun a => fn "_signal.sigwait" [a]) := refutedBy sgnWait_iff (.obj 2) ssgE
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
