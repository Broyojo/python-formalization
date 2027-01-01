import PyLean.TextLibs.Lzb.WrongStreams

/-! Lib/compression/_common/_streams.py: wrong functions that the laws of Lzb/Streams.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzEnd_wrong4 : ¬Law LzEnd (fun a => me a "close") := refutedBy lzEnd_iff me1 (lzSW [("RawIOBase.close", [nn]), ("close", [o 40])])
theorem lzEnd_wrong5 : ¬Law LzEnd (fun a => argF "RawIOBase.close" (fun _ => []) (lzEnd a)) := refutedBy lzEnd_iff me1 (lzSW [("RawIOBase.close", [nn]), ("close", [o 40])])
theorem lzCan_wrong1 : ¬Law LzCan (fun a => return .bool true) := refutedBy lzCan_iff me1 lzSW
theorem lzCan_wrong2 : ¬Law LzCan (fun a => me a "seekable") := refutedBy lzCan_iff me1 lzSW
theorem lzCan_wrong3 : ¬Law LzCan (fun a => do let f ← rd a "_fp"; me f "readable") := refutedBy lzCan_iff me1 lzSW
theorem lzCan_wrong4 : ¬Law LzCan (fun a => andV .none (lzCan a)) := refutedBy lzCan_iff me1 lzSW
/-- The length of b -/
theorem lzInto_wrong1 : ¬Law LzInto (fun a => andV (.int 4) (lzInto a)) := refutedBy lzInto_iff (me1, .obj 30) lzSW
theorem lzInto_wrong2 : ¬Law LzInto (fun a => argM "cast" (fun _ => [st "b"]) (lzInto a)) := refutedBy lzInto_iff (me1, .obj 30) lzSW
theorem lzInto_wrong3 : ¬Law LzInto (fun a => sk "[]=" (lzInto a)) := refutedBy lzInto_iff (me1, .obj 30) lzSW
theorem lzInto_wrong4 : ¬Law LzInto (fun a => argF "[]=" (fun l => [l.getD 0 .none, V.list [cls "slice", .none, .none, .none], l.getD 2 .none]) (lzInto a)) := refutedBy lzInto_iff (me1, .obj 30) lzSW
theorem lzInto_wrong5 : ¬Law LzInto (fun a => sk "with end" (lzInto a)) := refutedBy lzInto_iff (me1, .obj 30) lzSW
theorem lzInto_wrong6 : ¬Law LzInto (fun a => lzInto (a.1, .obj 99)) := refutedBy lzInto_iff (me1, .obj 30) lzSW
theorem lzRead_wrong1 : ¬Law LzRead (fun a => me a.1 "readall") := refutedBy lzRead_iff (me1, some (.int 5)) lzSW
theorem lzRead_wrong2 : ¬Law LzRead (fun a => lzRead (a.1, none)) := refutedBy lzRead_iff (me1, some (.int 5)) lzSW
theorem lzRead_wrong3 : ¬Law LzRead (fun a => lzRead (a.1, some (.int 6))) := refutedBy lzRead_iff (me1, some (.int 5)) lzSW
theorem lzRead_wrong4 : ¬Law LzRead (fun a => ns "_pos" (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) lzSW
theorem lzRead_wrong5 : ¬Law LzRead (fun a => setTo "_pos" (.int 2) (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) lzSW
/-- A block has its own size. -/
theorem lzRead_wrong6 : ¬Law LzRead (fun a => argM "read" (fun _ => [.int 5]) (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) lzSW
theorem lzRead_wrong7 : ¬Law LzRead (fun a => passL "EOFError" (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) (lzSW [("read", [bzA ""])])
/-- An exception that is no trailing error comes out. -/
theorem lzRead_wrong8 : ¬Law LzRead (fun a => passL "OSError" (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) (lzE ose)
/-- Garbage behind the last stream is passed over. -/
theorem lzRead_wrong9 : ¬Law LzRead (fun a => seeA "_trailing_error" (.ok (V.list [])) (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) (lzE ose (clsA "OSError"))
theorem lzRead_wrong10 : ¬Law LzRead (fun a => ns "_eof" (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) lzZ
theorem lzRead_wrong11 : ¬Law LzRead (fun a => setTo "_size" (.int 0) (lzRead a)) := refutedBy lzRead_iff (me1, some (.int 5)) lzZ
theorem lzRead_wrong12 : ¬Law LzRead (fun a => fail (builtinX "EOFError" [] (cs "Compressed file ended before the end-of-stream marker was reached"))) := refutedBy lzRead_iff (me1, some (.int 5)) lzZ
/-- One read only -/
theorem lzAll_wrong1 : ¬Law LzAll (fun a => me a.1 "read" [.int 9223372036854775807]) := refutedBy lzAll_iff (me1, fun _ => cs "X") (lzSW [("read", [bzA "ab", bzA "c", bzA ""])])
theorem lzAll_wrong2 : ¬Law LzAll (fun a => argM "read" (fun _ => [.int (-1)]) (lzAll a)) := refutedBy lzAll_iff (me1, fun _ => cs "X") (lzSW [("read", [bzA "ab", bzA "c", bzA ""])])
theorem lzAll_wrong3 : ¬Law LzAll (fun a => return bz "ab") := refutedBy lzAll_iff (me1, fun _ => cs "X") (lzSW [("read", [bzA "ab", bzA "c", bzA ""])])
theorem lzAll_wrong4 : ¬Law LzAll (fun a => passL "TypeError" (lzAll a)) := refutedBy lzAll_iff (me1, fun _ => cs "X") (lzSW [("read", [int 5, bzA ""])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
