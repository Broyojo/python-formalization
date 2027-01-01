import PyLean.TextLibs.Ctu.WrongUtil

/-! Lib/ctypes/util.py: wrong functions that the laws of Ctu/Util.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- LD_LIBRARY_PATH is not looked at. -/
theorem ctuLd_wrong1 : ¬Law CtuLd (fun a => hear "os.environ.get" nn (ctuLd a)) := refutedBy ctuLd_iff (st "m") cuW
theorem ctuLd_wrong2 : ¬Law CtuLd (fun a => nk "subprocess.Popen" (ctuLd a)) := refutedBy ctuLd_iff (st "m") cuW
theorem ctuLd_wrong3 : ¬Law CtuLd (fun a => sk "_is_elf" (ctuLd a)) := refutedBy ctuLd_iff (st "m") cuW
theorem ctuLd_wrong4 : ¬Law CtuLd (fun a => passL "KeyboardInterrupt" (ctuLd a)) := refutedBy ctuLd_iff (st "m") (cuW [("communicate", [cuKbd])])
theorem ctuLd_wrong5 : ¬Law CtuLd (fun a => argF "re.findall" (·.reverse) (ctuLd a)) := refutedBy ctuLd_iff (st "m") cuW
theorem ctuLd_wrong6 : ¬Law CtuLd (fun a => andV .none (ctuLd a)) := refutedBy ctuLd_iff (st "m") cuW
theorem ctuFind_wrong1 : ¬Law CtuFind (fun a => fn "_findSoname_ldconfig" [a]) := refutedBy ctuFind_iff (st "m") cuW
theorem ctuFind_wrong2 : ¬Law CtuFind (fun a => do let r ← fn "_findLib_gcc" [a]; fn "_get_soname" [r]) := refutedBy ctuFind_iff (st "m") cuW
theorem ctuFind_wrong3 : ¬Law CtuFind (fun a => sk "_get_soname" (ctuFind a)) := refutedBy ctuFind_iff (st "m") cuW
theorem ctuFind_wrong4 : ¬Law CtuFind (fun a => hear "_findSoname_ldconfig" (o 9) (ctuFind a)) := refutedBy ctuFind_iff (st "m") cuW
theorem ctuFind_wrong5 : ¬Law CtuFind (fun a => argF "_findLib_ld" (fun _ => [st "c"]) (ctuFind a)) := refutedBy ctuFind_iff (st "m") cuW
theorem ctuTest_wrong1 : ¬Law CtuTest (fun a => sk "print" (ctuTest a)) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
theorem ctuTest_wrong2 : ¬Law CtuTest (fun a => ctuTest false) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
theorem ctuTest_wrong3 : ¬Law CtuTest (fun a => argM "LoadLibrary" (fun _ => [st "libm.so.6"]) (ctuTest a)) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
theorem ctuTest_wrong4 : ¬Law CtuTest (fun a => return .none) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
theorem ctuTest_wrong5 : ¬Law CtuTest (fun a => seeA "platform" (.ok (st "darwin")) (ctuTest a)) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
theorem ctuTest_wrong6 : ¬Law CtuTest (fun a => seeA "name" (.ok (st "nt")) (ctuTest a)) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
theorem ctuTest_wrong7 : ¬Law CtuTest (fun a => seeA "platform" (.ok (st "aix")) (ctuTest a)) := refutedBy ctuTest_iff true (cuW [] [("name", .ok (st "posix"))])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
