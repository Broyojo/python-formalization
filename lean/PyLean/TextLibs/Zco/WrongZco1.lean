import PyLean.TextLibs.Zco.WrongZco

/-! Lib/encodings/zlib_codec.py, bz2_codec.py, and getregentry() of punycode.py and idna.py: wrong functions that the laws of Zco/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem zcoCode_wrong1 : ¬Law (ZcoCode "zlib.compress") (fun a => zcoCode "zlib.decompress" a) := refutedBy zcoCode_iff (bz "ab", none) zcW
/-- errors is not looked at. -/
theorem zcoCode_wrong2 : ¬Law (ZcoCode "zlib.compress") (fun a => zcoCode "zlib.compress" (a.1, none)) := refutedBy zcoCode_iff (bz "ab", some (st "ignore")) zcW
/-- The length is another one. -/
theorem zcoCode_wrong3 : ¬Law (ZcoCode "zlib.compress") (fun a => andV (V.list [bz "zz", .int 3]) (zcoCode "zlib.compress" a)) := refutedBy zcoCode_iff (bz "ab", none) zcW
/-- The first member only -/
theorem zcoCode_wrong4 : ¬Law (ZcoCode "zlib.compress") (fun a => andV (bz "zz") (zcoCode "zlib.compress" a)) := refutedBy zcoCode_iff (bz "ab", none) zcW
theorem zcoMethod_wrong1 : ¬Law (ZcoMethod "zlib.compress") (fun a => zcoMethod "zlib.decompress" a) := refutedBy zcoMethod_iff (me1, bz "ab", none) zcW
theorem zcoMethod_wrong2 : ¬Law (ZcoMethod "zlib.compress") (fun a => zcoMethod "zlib.compress" (a.1, a.2.1, none)) := refutedBy zcoMethod_iff (me1, bz "ab", some (st "ignore")) zcW
theorem zcoMethod_wrong3 : ¬Law (ZcoMethod "zlib.compress") (fun a => fn "zlib.compress" [a.2.1]) := refutedBy zcoMethod_iff (me1, bz "ab", none) zcW
theorem zcoMethod_wrong4 : ¬Law (ZcoMethod "zlib.compress") (fun a => zcoMethod "zlib.compress" (a.2.1, a.1, a.2.2)) := refutedBy zcoMethod_iff (me1, bz "ab", none) zcW
theorem zcoInit_wrong1 : ¬Law (ZcoInit "compressobj" "zlib.compressobj") (fun a => ns "errors" (zcoInit "compressobj" "zlib.compressobj" a)) := refutedBy zcoInit_iff (me1, none) zcW
theorem zcoInit_wrong2 : ¬Law (ZcoInit "compressobj" "zlib.compressobj") (fun a => ns "compressobj" (zcoInit "compressobj" "zlib.compressobj" a)) := refutedBy zcoInit_iff (me1, none) zcW
/-- errors=None is taken for the default. -/
theorem zcoInit_wrong3 : ¬Law (ZcoInit "compressobj" "zlib.compressobj") (fun a => zcoInit "compressobj" "zlib.compressobj" (a.1, none)) := refutedBy zcoInit_iff (me1, some .none) zcW
theorem zcoInit_wrong4 : ¬Law (ZcoInit "compressobj" "zlib.compressobj") (fun a => zcoInit "decompressobj" "zlib.compressobj" a) := refutedBy zcoInit_iff (me1, none) zcW
theorem zcoInit_wrong5 : ¬Law (ZcoInit "compressobj" "zlib.compressobj") (fun a => andV me1 (zcoInit "compressobj" "zlib.compressobj" a)) := refutedBy zcoInit_iff (me1, none) zcW
theorem zcoReset_wrong1 : ¬Law (ZcoReset "compressobj" "zlib.compressobj") (fun a => ns "compressobj" (zcoReset "compressobj" "zlib.compressobj" a)) := refutedBy zcoReset_iff me1 zcW
/-- None is put in its place. -/
theorem zcoReset_wrong2 : ¬Law (ZcoReset "compressobj" "zlib.compressobj") (fun a => setTo "compressobj" .none (zcoReset "compressobj" "zlib.compressobj" a)) := refutedBy zcoReset_iff me1 zcW
theorem zcoReset_wrong3 : ¬Law (ZcoReset "compressobj" "zlib.compressobj") (fun a => zcoReset "decompressobj" "zlib.compressobj" a) := refutedBy zcoReset_iff me1 zcW
theorem zcoReset_wrong4 : ¬Law (ZcoReset "compressobj" "zlib.compressobj") (fun a => andV me1 (zcoReset "compressobj" "zlib.compressobj" a)) := refutedBy zcoReset_iff me1 zcW
/-- flush() is not called at the end. -/
theorem zcoFeed_wrong1 : ¬Law (ZcoFeed "compressobj" "compress") (fun a => zcoFeed "compressobj" "compress" { a with final := none }) := refutedBy zcoFeed_iff (zcA (some (.bool true))) zcW
/-- final is true when it is left out. -/
theorem zcoFeed_wrong2 : ¬Law (ZcoFeed "compressobj" "compress") (fun a => zcoFeed "compressobj" "compress" { a with final := some (.bool true) }) := refutedBy zcoFeed_iff zcA zcW
/-- Only what flush() gives -/
theorem zcoFeed_wrong3 : ¬Law (ZcoFeed "compressobj" "compress") (fun a => andV (bz "f") (zcoFeed "compressobj" "compress" a)) := refutedBy zcoFeed_iff (zcA (some (.bool true))) zcW
/-- The two parts the other way -/
theorem zcoFeed_wrong4 : ¬Law (ZcoFeed "compressobj" "compress") (fun a => andV (bz "fc") (zcoFeed "compressobj" "compress" a)) := refutedBy zcoFeed_iff (zcA (some (.bool true))) zcW
theorem zcoFeed_wrong5 : ¬Law (ZcoFeed "compressobj" "compress") (fun a => sk "compress" (zcoFeed "compressobj" "compress" a)) := refutedBy zcoFeed_iff (zcA (some (.bool true))) zcW
theorem zcoFeed_wrong6 : ¬Law (ZcoFeed "compressobj" "compress") (fun a => zcoFeed "decompressobj" "compress" a) := refutedBy zcoFeed_iff (zcA (some (.bool true))) zcW
/-- An EOFError goes on. -/
theorem zcoTake_wrong1 : ¬Law (ZcoTake) (fun a => zcoFeed "decompressobj" "decompress" { a with final := none }) := refutedBy zcoTake_iff (zcA (some (.bool true))) (zcW [("decompress", [oops "EOFError"])])
/-- The answer is bytes. -/
theorem zcoTake_wrong2 : ¬Law (ZcoTake) (fun a => andV (bz "") (zcoTake a)) := refutedBy zcoTake_iff (zcA (some (.bool true))) (zcW [("decompress", [oops "EOFError"])])
/-- A ValueError is over, too. -/
theorem zcoTake_wrong3 : ¬Law (ZcoTake) (fun a => passL "ValueError" (zcoTake a)) := refutedBy zcoTake_iff (zcA (some (.bool true))) (zcW [("decompress", [err "ValueError"])])
theorem zcoTake_wrong4 : ¬Law (ZcoTake) (fun a => sk "decompress" (zcoTake a)) := refutedBy zcoTake_iff (zcA (some (.bool true))) zcW
theorem zcoEntry_wrong1 : ¬Law (ZcoEntry true "zlib" "zlib_encode" "zlib_decode") (fun a => zcoEntry true "bz2" "zlib_encode" "zlib_decode" a) := refutedBy zcoEntry_iff () zcW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
