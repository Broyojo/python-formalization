import PyLean.TextLibs.Lzb.WrongFiles

/-! Lib/lzma.py and Lib/bz2.py: wrong functions that the laws of Lzb/Files.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzClose_wrong5 : ¬Law (LzClose false) (fun a => ns "_compressor" (lzClose false a)) := refutedBy lzClose_iff me1 lzP
theorem lzClose_wrong6 : ¬Law (LzClose false) (fun a => ns "_closefp" (lzClose false a)) := refutedBy lzClose_iff me1 lzP
theorem lzClose_wrong7 : ¬Law (LzClose false) (fun a => passL "OSError" (lzClose false a)) := refutedBy lzClose_iff me1 (lzP 3 [("write", [ose])])
/-- The file is closed all the same. -/
theorem lzClose_wrong8 : ¬Law (LzClose false) (fun a => sk "close" (lzClose false a)) := refutedBy lzClose_iff me1 (lzP 3 [("write", [ose])])
/-- _buffer is set too -/
theorem lzClose_wrong9 : ¬Law (LzClose false) (fun a => lzClose true a) := refutedBy lzClose_iff me1 lzP
theorem lzmMake_wrong1 : ¬Law LzmMake (fun a => lzmMake { a with mode := some (st "w") }) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong2 : ¬Law LzmMake (fun a => lzmMake { a with format := some (.int 1) }) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong3 : ¬Law LzmMake (fun a => lzmMake { a with check := some (.int 4) }) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong4 : ¬Law LzmMake (fun a => lzmMake { a with preset := some (.int 6) }) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong5 : ¬Law LzmMake (fun a => ns "_closefp" (lzmMake a)) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong6 : ¬Law LzmMake (fun a => sk "io.BufferedReader" (lzmMake a)) := refutedBy lzmMake_iff lmA lzM
/-- Without trailing_error -/
theorem lzmMake_wrong7 : ¬Law LzmMake (fun a => argK "_streams.DecompressReader" (·.drop 1) (lzmMake a)) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong8 : ¬Law LzmMake (fun a => argF "builtins.open" (fun _ => [st "/x", st "r"]) (lzmMake a)) := refutedBy lzmMake_iff lmA lzM
theorem lzmMake_wrong9 : ¬Law LzmMake (fun a => passL "ValueError" (lzmMake a)) := refutedBy lzmMake_iff ({ lmA with mode := some (st "rw") }) lzM
theorem lzmMake_wrong10 : ¬Law LzmMake (fun a => passL "ValueError" (lzmMake a)) := refutedBy lzmMake_iff ({ lmA with check := some (.int 0) }) lzM
theorem lzmMake_wrong11 : ¬Law LzmMake (fun a => passL "TypeError" (lzmMake a)) := refutedBy lzmMake_iff ({ lmA with file := none }) lzM
theorem lzmMake_wrong12 : ¬Law LzmMake (fun a => argK "LZMACompressor" (·.take 1) (lzmMake a)) := refutedBy lzmMake_iff lmP lzM
theorem lzmMake_wrong13 : ¬Law LzmMake (fun a => setTo "_mode" (.int 2) (lzmMake a)) := refutedBy lzmMake_iff lmP lzM
theorem lzmMake_wrong14 : ¬Law LzmMake (fun a => ns "_pos" (lzmMake a)) := refutedBy lzmMake_iff lmP lzM
theorem lzbMake_wrong1 : ¬Law LzbMake (fun a => lzbMake { a with mode := some (st "a") }) := refutedBy lzbMake_iff lbA lzM
theorem lzbMake_wrong2 : ¬Law LzbMake (fun a => argK "_streams.DecompressReader" (fun _ => []) (lzbMake a)) := refutedBy lzbMake_iff lbA lzM
theorem lzbMake_wrong3 : ¬Law LzbMake (fun a => ns "_closefp" (lzbMake a)) := refutedBy lzbMake_iff lbA lzM
theorem lzbMake_wrong4 : ¬Law LzbMake (fun a => ns "_buffer" (lzbMake a)) := refutedBy lzbMake_iff lbA lzM
theorem lzbMake_wrong5 : ¬Law LzbMake (fun a => argF "builtins.open" (fun _ => [st "/x", st "r"]) (lzbMake a)) := refutedBy lzbMake_iff lbA lzM
/-- The level is looked at for reading too. -/
theorem lzbMake_wrong6 : ¬Law LzbMake (fun a => passL "ValueError" (lzbMake a)) := refutedBy lzbMake_iff ({ lbA with level := some (.int 10) }) lzM
theorem lzbMake_wrong7 : ¬Law LzbMake (fun a => passL "ValueError" (lzbMake a)) := refutedBy lzbMake_iff ({ lbA with mode := some (st "rw") }) lzM
theorem lzbMake_wrong8 : ¬Law LzbMake (fun a => passL "TypeError" (lzbMake a)) := refutedBy lzbMake_iff ({ lbA with file := .none }) lzM
theorem lzbMake_wrong9 : ¬Law LzbMake (fun a => lzbMake { a with level := some (.int 5) }) := refutedBy lzbMake_iff lbP lzM
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
