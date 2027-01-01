import PyLean.TextLibs.Lzb.WrongZstd

/-! Lib/compression/zstd/_zstdfile.py and __init__.py: wrong functions that the laws of Lzb/Zstd.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzsWrite_wrong1 : ¬Law LzsWrite (fun a => andV (.int 2) (lzsWrite a)) := refutedBy lzsWrite_iff (me1, bz "abc") zfP
theorem lzsWrite_wrong2 : ¬Law LzsWrite (fun a => sk "_check_can_write" (lzsWrite a)) := refutedBy lzsWrite_iff (me1, bz "abc") zfP
theorem lzsWrite_wrong3 : ¬Law LzsWrite (fun a => sk "write" (lzsWrite a)) := refutedBy lzsWrite_iff (me1, bz "abc") zfP
theorem lzsWrite_wrong4 : ¬Law LzsWrite (fun a => ns "_pos" (lzsWrite a)) := refutedBy lzsWrite_iff (me1, bz "abc") zfP
theorem lzsWrite_wrong5 : ¬Law LzsWrite (fun a => setTo "_pos" (.int 3) (lzsWrite a)) := refutedBy lzsWrite_iff (me1, bz "abc") zfP
/-- data itself is given, and not the view. -/
theorem lzsWrite_wrong6 : ¬Law LzsWrite (fun a => argM "compress" (fun _ => [.obj 31]) (lzsWrite a)) := refutedBy lzsWrite_iff (me1, .obj 30) zfP
theorem lzsSync_wrong1 : ¬Law LzsSync (fun a => lzsSync (a.1, some (.int 2))) := refutedBy lzsSync_iff (me1, none) zfP
theorem lzsSync_wrong2 : ¬Law LzsSync (fun a => return .none) := refutedBy lzsSync_iff (me1, none) zfP
theorem lzsSync_wrong3 : ¬Law LzsSync (fun a => sk "write" (lzsSync a)) := refutedBy lzsSync_iff (me1, none) zfP
theorem lzsSync_wrong4 : ¬Law LzsSync (fun a => sk "_check_not_closed" (lzsSync a)) := refutedBy lzsSync_iff (me1, none) zfP
theorem lzsSync_wrong5 : ¬Law LzsSync (fun a => argM "flush" (fun _ => []) (lzsSync a)) := refutedBy lzsSync_iff (me1, none) zfP
theorem lzsSync_wrong6 : ¬Law LzsSync (fun a => passL "ValueError" (lzsSync a)) := refutedBy lzsSync_iff (me1, some (.int 0)) zfP
/-- A block that was flushed is not flushed again. -/
theorem lzsSync_wrong7 : ¬Law LzsSync (fun a => seeA "last_mode" (int 0) (lzsSync a)) := refutedBy lzsSync_iff (me1, none) (zfP [] [("last_mode", int 1)])
/-- Nothing for a reader -/
theorem lzsSync_wrong8 : ¬Law LzsSync (fun a => seeA "_mode" (int 2) (lzsSync a)) := refutedBy lzsSync_iff (me1, none) zfW
theorem lzsRead_wrong1 : ¬Law LzsRead (fun a => lzsRead (a.1, some (.int 0))) := refutedBy lzsRead_iff (me1, none) zfW
theorem lzsRead_wrong2 : ¬Law LzsRead (fun a => sk "_check_can_read" (lzsRead a)) := refutedBy lzsRead_iff (me1, none) zfW
/-- None is -1. -/
theorem lzsRead_wrong3 : ¬Law LzsRead (fun a => lzAsk "_check_can_read" "read" (.int (-1)) a) := refutedBy lzsRead_iff (me1, some .none) zfW
theorem lzsRead_wrong4 : ¬Law LzsRead (fun a => lzAsk "_check_can_read" "read1" (.int (-1)) a) := refutedBy lzsRead_iff (me1, none) zfW
theorem lzsNext_wrong1 : ¬Law LzsNext (fun a => me a "readline") := refutedBy lzsNext_iff me1 (zfW [("readline", [bzA ""])])
theorem lzsNext_wrong2 : ¬Law LzsNext (fun a => return bz "") := refutedBy lzsNext_iff me1 (zfW [("readline", [bzA ""])])
theorem lzsNext_wrong3 : ¬Law LzsNext (fun a => passL "StopIteration" (lzsNext a)) := refutedBy lzsNext_iff me1 (zfW [("readline", [bzA ""])])
theorem lzsNext_wrong4 : ¬Law LzsNext (fun a => sk "_check_can_read" (lzsNext a)) := refutedBy lzsNext_iff me1 zfW
theorem lzsNext_wrong5 : ¬Law LzsNext (fun a => fail (builtinX "StopIteration" [] [])) := refutedBy lzsNext_iff me1 zfW
theorem lzsTell_wrong1 : ¬Law LzsTell (fun a => do let f ← rd a "_buffer"; me f "tell") := refutedBy lzsTell_iff me1 zfP
theorem lzsTell_wrong2 : ¬Law LzsTell (fun a => sk "_check_not_closed" (lzsTell a)) := refutedBy lzsTell_iff me1 zfP
theorem lzsTell_wrong3 : ¬Law LzsTell (fun a => andV .none (lzsTell a)) := refutedBy lzsTell_iff me1 zfP
theorem lzsTell_wrong4 : ¬Law LzsTell (fun a => rd a "_pos") := refutedBy lzsTell_iff me1 (zfW [] [("_mode", int 0)])
theorem lzsTell_wrong5 : ¬Law LzsTell (fun a => rd a "_pos") := refutedBy lzsTell_iff me1 zfW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
