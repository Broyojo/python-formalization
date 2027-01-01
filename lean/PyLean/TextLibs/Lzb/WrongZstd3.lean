import PyLean.TextLibs.Lzb.WrongZstd

/-! Lib/compression/zstd/_zstdfile.py and __init__.py: wrong functions that the laws of Lzb/Zstd.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzsGone_wrong1 : ¬Law LzsGone (fun a => return .bool true) := refutedBy lzsGone_iff me1 zfW
theorem lzsGone_wrong2 : ¬Law LzsGone (fun a => return .bool false) := refutedBy lzsGone_iff me1 zfW
theorem lzsGone_wrong3 : ¬Law LzsGone (fun a => do let f ← rd a "_fp"; return .bool (decide (f = .none))) := refutedBy lzsGone_iff me1 zfW
theorem lzsGone_wrong4 : ¬Law LzsGone (fun a => lzHas 0 a) := refutedBy lzsGone_iff me1 zfW
theorem lzsOpen_wrong1 : ¬Law LzsOpen (fun a => lzsOpen { a with mode := some (st "r") }) := refutedBy lzsOpen_iff zopA zfW
theorem lzsOpen_wrong2 : ¬Law LzsOpen (fun a => lzsOpen { a with level := some (.int 3) }) := refutedBy lzsOpen_iff zopA zfW
theorem lzsOpen_wrong3 : ¬Law LzsOpen (fun a => passL "ValueError" (lzsOpen a)) := refutedBy lzsOpen_iff ({ zopA with newline := some (st "") }) zfW
theorem lzsOpen_wrong4 : ¬Law LzsOpen (fun a => passL "ValueError" (lzsOpen a)) := refutedBy lzsOpen_iff ({ zopA with mode := some (st "rtb") }) zfW
/-- The text has other quotes than that of lzma. -/
theorem lzsOpen_wrong5 : ¬Law LzsOpen (fun a => fail (valueX (cs "Argument 'errors' not supported in binary mode"))) := refutedBy lzsOpen_iff ({ zopA with errors := some (st "strict") }) zfW
theorem lzsOpen_wrong6 : ¬Law LzsOpen (fun a => argF "ZstdFile" (fun _ => [st "/x", st "rt"]) (lzsOpen a)) := refutedBy lzsOpen_iff zopT zfW
theorem lzsOpen_wrong7 : ¬Law LzsOpen (fun a => argF "io.TextIOWrapper" (·.take 1) (lzsOpen a)) := refutedBy lzsOpen_iff zopT zfW
/-- No text_encoding() here -/
theorem lzsOpen_wrong8 : ¬Law LzsOpen (fun a => argF "io.TextIOWrapper" (fun l => [l.getD 0 .none, st "locale", .none, .none]) (lzsOpen a)) := refutedBy lzsOpen_iff zopT zfW
theorem lzsInfo_wrong1 : ¬Law LzsInfo (fun a => return .none) := refutedBy lzsInfo_iff (me1, .int 5, .int 7) zfW
theorem lzsInfo_wrong2 : ¬Law LzsInfo (fun a => lzsInfo (a.1, a.2.2, a.2.1)) := refutedBy lzsInfo_iff (me1, .int 5, .int 7) zfW
theorem lzsInfo_wrong3 : ¬Law LzsInfo (fun a => argF "super().__setattr__" (·.drop 1) (lzsInfo a)) := refutedBy lzsInfo_iff (me1, .int 5, .int 7) zfW
theorem lzsInfo_wrong4 : ¬Law LzsInfo (fun a => andV a.1 (lzsInfo a)) := refutedBy lzsInfo_iff (me1, .int 5, .int 7) zfW
theorem lzsShow_wrong1 : ¬Law LzsShow (fun a => return st "FrameInfo(5, 0)") := refutedBy lzsShow_iff me1 zfW
theorem lzsShow_wrong2 : ¬Law LzsShow (fun a => do let d ← rd a "decompressed_size"; let _ ← rd a "dictionary_id"; return .str (cs "FrameInfo(decompressed_size=" ++ cs "5" ++ cs ")")) := refutedBy lzsShow_iff me1 zfW
theorem lzsShow_wrong3 : ¬Law LzsShow (fun a => andV (st "FrameInfo(decompressed_size=5, dictionary_id=5)") (lzsShow a)) := refutedBy lzsShow_iff me1 zfW
theorem lzsShow_wrong4 : ¬Law LzsShow (fun a => andV (st "FrameInfo(decompressed_size=5,dictionary_id=0)") (lzsShow a)) := refutedBy lzsShow_iff me1 zfW
theorem lzsFixed_wrong1 : ¬Law LzsFixed (fun a => return .none) := refutedBy lzsFixed_iff (me1, st "a", .int 1) zfW
theorem lzsFixed_wrong2 : ¬Law LzsFixed (fun a => fail (builtinX "AttributeError" [] (cs "can't set attribute a"))) := refutedBy lzsFixed_iff (me1, st "a", .int 1) zfW
theorem lzsFixed_wrong3 : ¬Law LzsFixed (fun a => fail (typeX (cs "can't set attribute 'a'"))) := refutedBy lzsFixed_iff (me1, st "a", .int 1) zfW
theorem lzsFixed_wrong4 : ¬Law LzsFixed (fun a => fn "super().__setattr__" [a.1, a.2.1, a.2.2]) := refutedBy lzsFixed_iff (me1, st "a", .int 1) zfW
theorem lzsHead_wrong1 : ¬Law LzsHead (fun a => fn "FrameInfo" [.int 5]) := refutedBy lzsHead_iff (bz "zz") zfW
theorem lzsHead_wrong2 : ¬Law LzsHead (fun a => argF "FrameInfo" (·.reverse) (lzsHead a)) := refutedBy lzsHead_iff (bz "zz") zfW
theorem lzsHead_wrong3 : ¬Law LzsHead (fun a => argF "FrameInfo" (fun l => [V.list l]) (lzsHead a)) := refutedBy lzsHead_iff (bz "zz") zfW
theorem lzsHead_wrong4 : ¬Law LzsHead (fun a => argF "_zstd.get_frame_info" (fun _ => []) (lzsHead a)) := refutedBy lzsHead_iff (bz "zz") zfW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
