import PyLean.TextLibs.Zco.WrongZco

/-! Lib/encodings/zlib_codec.py, bz2_codec.py, and getregentry() of punycode.py and idna.py: wrong functions that the laws of Zco/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem zcoEntry_wrong2 : ¬Law (ZcoEntry true "zlib" "zlib_encode" "zlib_decode") (fun a => zcoEntry true "zlib" "zlib_decode" "zlib_encode" a) := refutedBy zcoEntry_iff () zcW
/-- It counts as a codec of texts. -/
theorem zcoEntry_wrong3 : ¬Law (ZcoEntry true "zlib" "zlib_encode" "zlib_decode") (fun a => argK "codecs.CodecInfo" (·.take 7) (zcoEntry true "zlib" "zlib_encode" "zlib_decode" a)) := refutedBy zcoEntry_iff () zcW
theorem zcoEntry_wrong4 : ¬Law (ZcoEntry true "zlib" "zlib_encode" "zlib_decode") (fun a => andV .none (zcoEntry true "zlib" "zlib_encode" "zlib_decode" a)) := refutedBy zcoEntry_iff () zcW
theorem zcoPair_wrong1 : ¬Law (ZcoPair "punycode") (fun a => zcoPair "idna" a) := refutedBy zcoPair_iff () zcW
/-- Both methods are those of one object. -/
theorem zcoPair_wrong2 : ¬Law (ZcoPair "punycode") (fun a => hear "Codec" (o 50) (zcoPair "punycode" a)) := refutedBy zcoPair_iff () zcW
theorem zcoPair_wrong3 : ¬Law (ZcoPair "punycode") (fun a => argK "codecs.CodecInfo" (·.take 6) (zcoPair "punycode" a)) := refutedBy zcoPair_iff () zcW
theorem zcoPair_wrong4 : ¬Law (ZcoPair "punycode") (fun a => andV .none (zcoPair "punycode" a)) := refutedBy zcoPair_iff () zcW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
