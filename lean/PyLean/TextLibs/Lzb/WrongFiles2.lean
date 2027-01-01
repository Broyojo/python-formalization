import PyLean.TextLibs.Lzb.WrongFiles

/-! Lib/lzma.py and Lib/bz2.py: wrong functions that the laws of Lzb/Files.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzName_wrong1 : ¬Law LzName (fun a => rd a "name") := refutedBy lzName_iff me1 lzSW
theorem lzName_wrong2 : ¬Law LzName (fun a => sk "_check_not_closed" (lzName a)) := refutedBy lzName_iff me1 lzSW
theorem lzName_wrong3 : ¬Law LzName (fun a => return st "/x") := refutedBy lzName_iff me1 lzSW
theorem lzMode_wrong1 : ¬Law (LzMode 3) (fun a => return st "r") := refutedBy lzMode_iff me1 lzSW
theorem lzMode_wrong2 : ¬Law (LzMode 3) (fun a => return st "wb") := refutedBy lzMode_iff me1 lzSW
theorem lzMode_wrong3 : ¬Law (LzMode 3) (fun a => rd a "_mode") := refutedBy lzMode_iff me1 lzSW
theorem lzMode_wrong4 : ¬Law (LzMode 3) (fun a => return st "rb") := refutedBy lzMode_iff me1 lzP
theorem lzTellF_wrong1 : ¬Law LzTellF (fun a => sk "_check_not_closed" (lzTellF a)) := refutedBy lzTellF_iff me1 lzSW
theorem lzTellF_wrong2 : ¬Law LzTellF (fun a => rd a "_pos") := refutedBy lzTellF_iff me1 lzSW
theorem lzTellF_wrong3 : ¬Law LzTellF (fun a => do let f ← rd a "_buffer"; me f "tell") := refutedBy lzTellF_iff me1 lzSW
theorem lzTellF_wrong4 : ¬Law LzTellF (fun a => me a "tell") := refutedBy lzTellF_iff me1 lzSW
theorem lzTellF_wrong5 : ¬Law LzTellF (fun a => do let f ← rd a "_buffer"; me f "tell") := refutedBy lzTellF_iff me1 lzP
theorem lzGone_wrong1 : ¬Law LzGone (fun a => return .bool true) := refutedBy lzGone_iff me1 lzSW
theorem lzGone_wrong2 : ¬Law LzGone (fun a => return .bool false) := refutedBy lzGone_iff me1 lzSW
theorem lzGone_wrong3 : ¬Law LzGone (fun a => rd a "_fp") := refutedBy lzGone_iff me1 lzSW
theorem lzGone_wrong4 : ¬Law LzGone (fun a => rd a "closed") := refutedBy lzGone_iff me1 lzSW
/-- The length of what was compressed -/
theorem lzWrite_wrong1 : ¬Law LzWrite (fun a => andV (.int 2) (lzWrite a)) := refutedBy lzWrite_iff (me1, bz "abc") lzP
theorem lzWrite_wrong2 : ¬Law LzWrite (fun a => sk "_check_can_write" (lzWrite a)) := refutedBy lzWrite_iff (me1, bz "abc") lzP
theorem lzWrite_wrong3 : ¬Law LzWrite (fun a => sk "write" (lzWrite a)) := refutedBy lzWrite_iff (me1, bz "abc") lzP
theorem lzWrite_wrong4 : ¬Law LzWrite (fun a => argM "write" (fun _ => [bz "abc"]) (lzWrite a)) := refutedBy lzWrite_iff (me1, bz "abc") lzP
theorem lzWrite_wrong5 : ¬Law LzWrite (fun a => ns "_pos" (lzWrite a)) := refutedBy lzWrite_iff (me1, bz "abc") lzP
theorem lzWrite_wrong6 : ¬Law LzWrite (fun a => setTo "_pos" (.int 3) (lzWrite a)) := refutedBy lzWrite_iff (me1, bz "abc") lzP
/-- Not the view -/
theorem lzWrite_wrong7 : ¬Law LzWrite (fun a => argM "compress" (fun _ => [.obj 30]) (lzWrite a)) := refutedBy lzWrite_iff (me1, .obj 30) lzP
theorem lzWrite_wrong8 : ¬Law LzWrite (fun a => passL "TypeError" (lzWrite a)) := refutedBy lzWrite_iff (me1, .obj 30) (lzP 3 [("memoryview", [oops "TypeError"])])
theorem lzClose_wrong1 : ¬Law (LzClose false) (fun a => sk "flush" (lzClose false a)) := refutedBy lzClose_iff me1 lzP
theorem lzClose_wrong2 : ¬Law (LzClose false) (fun a => sk "write" (lzClose false a)) := refutedBy lzClose_iff me1 lzP
theorem lzClose_wrong3 : ¬Law (LzClose false) (fun a => sk "close" (lzClose false a)) := refutedBy lzClose_iff me1 lzP
theorem lzClose_wrong4 : ¬Law (LzClose false) (fun a => ns "_fp" (lzClose false a)) := refutedBy lzClose_iff me1 lzP
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
