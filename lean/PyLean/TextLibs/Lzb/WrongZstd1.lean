import PyLean.TextLibs.Lzb.WrongZstd

/-! Lib/compression/zstd/_zstdfile.py and __init__.py: wrong functions that the laws of Lzb/Zstd.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzsBytes_wrong1 : ¬Law LzsBytes (fun a => return .int 4) := refutedBy lzsBytes_iff (.obj 30) zfW
theorem lzsBytes_wrong2 : ¬Law LzsBytes (fun a => sk "with end" (lzsBytes a)) := refutedBy lzsBytes_iff (.obj 30) zfW
theorem lzsBytes_wrong3 : ¬Law LzsBytes (fun a => argF "memoryview" (fun _ => [.none]) (lzsBytes a)) := refutedBy lzsBytes_iff (.obj 30) zfW
theorem lzsBytes_wrong4 : ¬Law LzsBytes (fun a => return .int 0) := refutedBy lzsBytes_iff (bz "abc") zfW
theorem lzsBytes_wrong5 : ¬Law LzsBytes (fun a => andV (.int 3) (fn "memoryview" [a])) := refutedBy lzsBytes_iff (bz "abc") zfW
theorem lzsMake_wrong1 : ¬Law LzsMake (fun a => lzsMake { a with mode := some (st "w") }) := refutedBy lzsMake_iff zsA zfW
theorem lzsMake_wrong2 : ¬Law LzsMake (fun a => lzsMake { a with dict := some (.obj 5) }) := refutedBy lzsMake_iff zsA zfW
theorem lzsMake_wrong3 : ¬Law LzsMake (fun a => argF "io.open" (fun _ => [st "/x", st "r"]) (lzsMake a)) := refutedBy lzsMake_iff zsA zfW
theorem lzsMake_wrong4 : ¬Law LzsMake (fun a => ns "_close_fp" (lzsMake a)) := refutedBy lzsMake_iff zsA zfW
theorem lzsMake_wrong5 : ¬Law LzsMake (fun a => argK "_streams.DecompressReader" (·.reverse) (lzsMake a)) := refutedBy lzsMake_iff zsA zfW
/-- There is no trailing_error here. -/
theorem lzsMake_wrong6 : ¬Law LzsMake (fun a => argK "_streams.DecompressReader" ((cs "trailing_error", cls "ZstdError") :: ·) (lzsMake a)) := refutedBy lzsMake_iff zsA zfW
theorem lzsMake_wrong7 : ¬Law LzsMake (fun a => passL "TypeError" (lzsMake a)) := refutedBy lzsMake_iff ({ zsA with level := some (.int 3) }) zfW
theorem lzsMake_wrong8 : ¬Law LzsMake (fun a => passL "TypeError" (lzsMake a)) := refutedBy lzsMake_iff ({ zsA with options := some (.int 3) }) zfW
theorem lzsMake_wrong9 : ¬Law LzsMake (fun a => passL "TypeError" (lzsMake a)) := refutedBy lzsMake_iff ({ zsA with file := .none }) zfW
theorem lzsMake_wrong10 : ¬Law LzsMake (fun a => passL "ValueError" (lzsMake a)) := refutedBy lzsMake_iff ({ zsA with mode := some .none }) zfW
theorem lzsMake_wrong11 : ¬Law LzsMake (fun a => passL "ValueError" (lzsMake a)) := refutedBy lzsMake_iff ({ zsA with mode := some (st "rbb") }) zfW
theorem lzsMake_wrong12 : ¬Law LzsMake (fun a => argK "ZstdCompressor" (·.drop 1) (lzsMake a)) := refutedBy lzsMake_iff zsO zfW
theorem lzsMake_wrong13 : ¬Law LzsMake (fun a => setTo "_mode" (.int 1) (lzsMake a)) := refutedBy lzsMake_iff zsO zfW
theorem lzsMake_wrong14 : ¬Law LzsMake (fun a => ns "_pos" (lzsMake a)) := refutedBy lzsMake_iff zsO zfW
/-- flush() without its mode -/
theorem lzsClose_wrong1 : ¬Law LzsClose (fun a => argM "flush" (fun _ => []) (lzsClose a)) := refutedBy lzsClose_iff me1 zfP
theorem lzsClose_wrong2 : ¬Law LzsClose (fun a => setTo "_mode" (.int 2) (lzsClose a)) := refutedBy lzsClose_iff me1 zfP
theorem lzsClose_wrong3 : ¬Law LzsClose (fun a => sk "close" (lzsClose a)) := refutedBy lzsClose_iff me1 zfP
theorem lzsClose_wrong4 : ¬Law LzsClose (fun a => ns "_fp" (lzsClose a)) := refutedBy lzsClose_iff me1 zfP
theorem lzsClose_wrong5 : ¬Law LzsClose (fun a => ns "_compressor" (lzsClose a)) := refutedBy lzsClose_iff me1 zfP
theorem lzsClose_wrong6 : ¬Law LzsClose (fun a => ns "_close_fp" (lzsClose a)) := refutedBy lzsClose_iff me1 zfP
theorem lzsClose_wrong7 : ¬Law LzsClose (fun a => passL "OSError" (lzsClose a)) := refutedBy lzsClose_iff me1 (zfP [("flush", [ose])])
theorem lzsClose_wrong8 : ¬Law LzsClose (fun a => sk "close" (lzsClose a)) := refutedBy lzsClose_iff me1 (zfP [("flush", [ose])])
theorem lzsClose_wrong9 : ¬Law LzsClose (fun a => ns "_buffer" (lzsClose a)) := refutedBy lzsClose_iff me1 zfW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
