import PyLean.TextLibs.Lzb.WrongZstd

/-! Lib/compression/zstd/_zstdfile.py and __init__.py: wrong functions that the laws of Lzb/Zstd.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzsTrain_wrong1 : ¬Law LzsTrain (fun a => lzsTrain { a with size := .int 8 }) := refutedBy lzsTrain_iff ztrA zfW
theorem lzsTrain_wrong2 : ¬Law LzsTrain (fun a => argF "_zstd.train_dict" (fun l => [l.getD 0 .none, V.list [.int 1, .int 2], l.getD 2 .none]) (lzsTrain a)) := refutedBy lzsTrain_iff ztrA zfW
theorem lzsTrain_wrong3 : ¬Law LzsTrain (fun a => argF "_zstd.train_dict" (·.take 2) (lzsTrain a)) := refutedBy lzsTrain_iff ztrA zfW
theorem lzsTrain_wrong4 : ¬Law LzsTrain (fun a => sk "ZstdDict" (lzsTrain a)) := refutedBy lzsTrain_iff ztrA zfW
theorem lzsTrain_wrong5 : ¬Law LzsTrain (fun a => passL "ValueError" (lzsTrain a)) := refutedBy lzsTrain_iff ({ ztrA with samples := V.list [bz ""] }) zfW
theorem lzsTrain_wrong6 : ¬Law LzsTrain (fun a => passL "TypeError" (lzsTrain a)) := refutedBy lzsTrain_iff ({ ztrA with size := .none }) zfW
/-- The name has quotes. -/
theorem lzsTrain_wrong7 : ¬Law LzsTrain (fun a => fail (typeX (cs "dict_size must be an int object, not NoneType."))) := refutedBy lzsTrain_iff ({ ztrA with size := .none }) zfW
theorem lzsFinal_wrong1 : ¬Law LzsFinal (fun a => lzsFinal { a with level := .int 4 }) := refutedBy lzsFinal_iff zfiA zfW
theorem lzsFinal_wrong2 : ¬Law LzsFinal (fun a => lzsFinal { a with size := a.level, level := a.size }) := refutedBy lzsFinal_iff zfiA zfW
theorem lzsFinal_wrong3 : ¬Law LzsFinal (fun a => argF "_zstd.finalize_dict" (·.drop 1) (lzsFinal a)) := refutedBy lzsFinal_iff zfiA zfW
theorem lzsFinal_wrong4 : ¬Law LzsFinal (fun a => sk "ZstdDict" (lzsFinal a)) := refutedBy lzsFinal_iff zfiA zfW
theorem lzsFinal_wrong5 : ¬Law LzsFinal (fun a => passL "ValueError" (lzsFinal a)) := refutedBy lzsFinal_iff ({ zfiA with samples := V.list [] }) zfW
theorem lzsFinal_wrong6 : ¬Law LzsFinal (fun a => passL "TypeError" (lzsFinal a)) := refutedBy lzsFinal_iff ({ zfiA with dict := .none }) zfW
theorem lzsFinal_wrong7 : ¬Law LzsFinal (fun a => passL "TypeError" (lzsFinal a)) := refutedBy lzsFinal_iff ({ zfiA with size := .none }) zfW
theorem lzsFinal_wrong8 : ¬Law LzsFinal (fun a => passL "TypeError" (lzsFinal a)) := refutedBy lzsFinal_iff ({ zfiA with level := .none }) zfW
/-- dict_size is looked at first. -/
theorem lzsFinal_wrong9 : ¬Law LzsFinal (fun a => fail (typeX (cs "level argument should be an int object."))) := refutedBy lzsFinal_iff ({ zfiA with size := .none, level := .none }) zfW
theorem lzsPack_wrong1 : ¬Law LzsPack (fun a => lzsPack { a with level := some (.int 3) }) := refutedBy lzsPack_iff zpaA zfW
theorem lzsPack_wrong2 : ¬Law LzsPack (fun a => argK "compress" (fun _ => [(cs "mode", .int 1)]) (lzsPack a)) := refutedBy lzsPack_iff zpaA zfW
theorem lzsPack_wrong3 : ¬Law LzsPack (fun a => nk "compress" (lzsPack a)) := refutedBy lzsPack_iff zpaA zfW
theorem lzsPack_wrong4 : ¬Law LzsPack (fun a => andV (bz "") (lzsPack a)) := refutedBy lzsPack_iff zpaA zfW
theorem lzsUnpack_wrong1 : ¬Law LzsUnpack (fun a => lzsUnpack { a with dict := some (.obj 5) }) := refutedBy lzsUnpack_iff zunA (zfW [] [("eof", yes)])
theorem lzsUnpack_wrong2 : ¬Law LzsUnpack (fun a => lzsUnpack { a with options := some (dictV []) }) := refutedBy lzsUnpack_iff zunA (zfW [] [("eof", yes)])
theorem lzsUnpack_wrong3 : ¬Law LzsUnpack (fun a => argK "ZstdDecompressor" (·.reverse) (lzsUnpack a)) := refutedBy lzsUnpack_iff zunA (zfW [] [("eof", yes)])
theorem lzsUnpack_wrong4 : ¬Law LzsUnpack (fun a => passL "ZstdError" (lzsUnpack a)) := refutedBy lzsUnpack_iff zunA zfW
theorem lzsUnpack_wrong5 : ¬Law LzsUnpack (fun a => passL "OSError" (lzsUnpack a)) := refutedBy lzsUnpack_iff zunA (zfW [("decompress", [ose])])
theorem lzsUnpack_wrong6 : ¬Law LzsUnpack (fun a => argM "decompress" (fun _ => [bz ""]) (lzsUnpack a)) := refutedBy lzsUnpack_iff zunA (zfW [] [("eof", yes)])
theorem lzsBounds_wrong1 : ¬Law (LzsBounds true) (fun a => lzsBounds false a) := refutedBy lzsBounds_iff me1 zfW
theorem lzsBounds_wrong2 : ¬Law (LzsBounds true) (fun a => nk "_zstd.get_param_bounds" (lzsBounds true a)) := refutedBy lzsBounds_iff me1 zfW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
