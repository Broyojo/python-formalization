import PyLean.TextLibs.Lzb.WrongStreams

/-! Lib/compression/_common/_streams.py: wrong functions that the laws of Lzb/Streams.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzBack_wrong1 : ¬Law LzBack (fun a => sk "seek" (lzBack a)) := refutedBy lzBack_iff me1 (lzSW [("", [o 13])])
theorem lzBack_wrong2 : ¬Law LzBack (fun a => argM "seek" (fun _ => [.int 0, .int 1]) (lzBack a)) := refutedBy lzBack_iff me1 (lzSW [("", [o 13])])
theorem lzBack_wrong3 : ¬Law LzBack (fun a => setTo "_eof" (.bool true) (lzBack a)) := refutedBy lzBack_iff me1 (lzSW [("", [o 13])])
theorem lzBack_wrong4 : ¬Law LzBack (fun a => ns "_pos" (lzBack a)) := refutedBy lzBack_iff me1 (lzSW [("", [o 13])])
/-- The old decoder is kept. -/
theorem lzBack_wrong5 : ¬Law LzBack (fun a => ns "_decompressor" (lzBack a)) := refutedBy lzBack_iff me1 (lzSW [("", [o 13])])
theorem lzBack_wrong6 : ¬Law LzBack (fun a => andV a (lzBack a)) := refutedBy lzBack_iff me1 (lzSW [("", [o 13])])
theorem lzSeek_wrong1 : ¬Law LzSeek (fun a => lzSeek (a.1, a.2.1, some (.int 1))) := refutedBy lzSeek_iff (me1, .int 200, none) lzSW
theorem lzSeek_wrong2 : ¬Law LzSeek (fun a => rd a.1 "_pos") := refutedBy lzSeek_iff (me1, .int 200, none) lzSW
theorem lzSeek_wrong3 : ¬Law LzSeek (fun a => return a.2.1) := refutedBy lzSeek_iff (me1, .int 200, none) lzSW
theorem lzSeek_wrong4 : ¬Law LzSeek (fun a => lzSeek (a.1, .int 201, none)) := refutedBy lzSeek_iff (me1, .int 200, none) lzSW
theorem lzSeek_wrong5 : ¬Law LzSeek (fun a => sk "_rewind" (lzSeek a)) := refutedBy lzSeek_iff (me1, .int 5, none) lzSW
theorem lzSeek_wrong6 : ¬Law LzSeek (fun a => passL "ValueError" (lzSeek a)) := refutedBy lzSeek_iff (me1, .int 0, some (.int 3)) lzSW
/-- The end is known only when all was read. -/
theorem lzSeek_wrong7 : ¬Law LzSeek (fun a => seeA "_size" (.ok (.int 90)) (lzSeek a)) := refutedBy lzSeek_iff (me1, .int (-5), some (.int 2)) lzSW
theorem lzTell_wrong1 : ¬Law LzTell (fun a => return .int 0) := refutedBy lzTell_iff me1 lzSW
theorem lzTell_wrong2 : ¬Law LzTell (fun a => rd a "_size") := refutedBy lzTell_iff me1 lzSW
theorem lzTell_wrong3 : ¬Law LzTell (fun a => me a "tell") := refutedBy lzTell_iff me1 lzSW
theorem lzTell_wrong4 : ¬Law LzTell (fun a => andV .none (lzTell a)) := refutedBy lzTell_iff me1 lzSW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
