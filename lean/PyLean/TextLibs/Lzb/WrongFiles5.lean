import PyLean.TextLibs.Lzb.WrongFiles

/-! Lib/lzma.py and Lib/bz2.py: wrong functions that the laws of Lzb/Files.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Without flush() -/
theorem lzmPack_wrong4 : ¬Law LzmPack (fun a => return bz "pq") := refutedBy lzmPack_iff ⟨bz "abc", none, none, none, none⟩ lzM
theorem lzmPack_wrong5 : ¬Law LzmPack (fun a => andV (bz "rspq") (lzmPack a)) := refutedBy lzmPack_iff ⟨bz "abc", none, none, none, none⟩ lzM
theorem lzbPack_wrong1 : ¬Law LzbPack (fun a => lzbPack (a.1, some (.int 5))) := refutedBy lzbPack_iff (bz "abc", none) lzM
theorem lzbPack_wrong2 : ¬Law LzbPack (fun a => return bz "pq") := refutedBy lzbPack_iff (bz "abc", none) lzM
theorem lzbPack_wrong3 : ¬Law LzbPack (fun a => argM "compress" (fun _ => [bz ""]) (lzbPack a)) := refutedBy lzbPack_iff (bz "abc", none) lzM
theorem lzbPack_wrong4 : ¬Law LzbPack (fun a => andV (bz "rspq") (lzbPack a)) := refutedBy lzbPack_iff (bz "abc", none) lzM
theorem lzmUnpack_wrong1 : ¬Law LzmUnpack (fun a => lzmUnpack { a with format := some (.int 1) }) := refutedBy lzmUnpack_iff luA lzQ
theorem lzmUnpack_wrong2 : ¬Law LzmUnpack (fun a => lzmUnpack { a with memlimit := some (.int 5) }) := refutedBy lzmUnpack_iff luA lzQ
theorem lzmUnpack_wrong3 : ¬Law LzmUnpack (fun a => argM "decompress" (fun _ => [bz ""]) (lzmUnpack a)) := refutedBy lzmUnpack_iff luA lzQ
/-- Without an end of the stream -/
theorem lzmUnpack_wrong4 : ¬Law LzmUnpack (fun a => passL "LZMAError" (lzmUnpack a)) := refutedBy lzmUnpack_iff luA lzM
/-- Nothing was read before. -/
theorem lzmUnpack_wrong5 : ¬Law LzmUnpack (fun a => passL "LZMAError" (lzmUnpack a)) := refutedBy lzmUnpack_iff luA (lzM [("decompress", [oops "LZMAError"])])
/-- What is no stream behind one is passed over. -/
theorem lzmUnpack_wrong6 : ¬Law LzmUnpack (fun a => fail (builtinX "LZMAError" [] (cs "x"))) := refutedBy lzmUnpack_iff luA (lzU (oops "LZMAError"))
theorem lzmUnpack_wrong7 : ¬Law LzmUnpack (fun a => passL "OSError" (lzmUnpack a)) := refutedBy lzmUnpack_iff luA (lzU ose)
theorem lzbUnpack_wrong1 : ¬Law LzbUnpack (fun a => return .none) := refutedBy lzbUnpack_iff (bz "zz", fun _ => cs "X") lzQ
theorem lzbUnpack_wrong2 : ¬Law LzbUnpack (fun a => argM "decompress" (fun _ => [bz ""]) (lzbUnpack a)) := refutedBy lzbUnpack_iff (bz "zz", fun _ => cs "X") lzQ
theorem lzbUnpack_wrong3 : ¬Law LzbUnpack (fun a => passL "ValueError" (lzbUnpack a)) := refutedBy lzbUnpack_iff (bz "zz", fun _ => cs "X") lzM
theorem lzbUnpack_wrong4 : ¬Law LzbUnpack (fun a => passL "OSError" (lzbUnpack a)) := refutedBy lzbUnpack_iff (bz "zz", fun _ => cs "X") (lzM [("decompress", [ose])])
theorem lzbUnpack_wrong5 : ¬Law LzbUnpack (fun a => fail (builtinX "OSError" [] (cs "x"))) := refutedBy lzbUnpack_iff (bz "zz", fun _ => cs "X") (lzU ose)
/-- No data is no stream. -/
theorem lzbUnpack_wrong6 : ¬Law LzbUnpack (fun a => do let _ ← app (cls "BZ2Decompressor") []; return bz "") := refutedBy lzbUnpack_iff (bz "", fun _ => cs "X") lzQ
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
