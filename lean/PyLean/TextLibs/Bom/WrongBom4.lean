import PyLean.TextLibs.Bom.WrongBom

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py: wrong functions that the laws of Bom/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem bomWideState_wrong4 : ¬Law BomWideState (fun a => rd a "encoder") := refutedBy bomWideState_iff me1 boW
theorem bomWidePut_wrong1 : ¬Law (BomWidePut bom16) (fun a => bomWidePut bom32 a) := refutedBy bomWidePut_iff (me1, .int 0) boW
theorem bomWidePut_wrong2 : ¬Law (BomWidePut bom16) (fun a => setTo "encoder" .none (bomWidePut bom16 a)) := refutedBy bomWidePut_iff (me1, .int 0) boW
theorem bomWidePut_wrong3 : ¬Law (BomWidePut bom16) (fun a => setTo "encoder" (cls "codecs.utf_16_le_encode") (bomWidePut bom16 a)) := refutedBy bomWidePut_iff (me1, .int 2) boW
theorem bomWidePut_wrong4 : ¬Law (BomWidePut bom16) (fun a => setTo "encoder" (cls "codecs.utf_16_le_encode") (bomWidePut bom16 a)) := refutedBy bomWidePut_iff (me1, .int 0) boBig
theorem bomWideBuf_wrong1 : ¬Law (BomWideBuf bom16) (fun a => bomWideBuf bom32 a) := refutedBy bomWideBuf_iff (bbA, knA) boW
theorem bomWideBuf_wrong2 : ¬Law (BomWideBuf bom16) (fun a => ns "decoder" (bomWideBuf bom16 a)) := refutedBy bomWideBuf_iff (bbA, knA) boW
theorem bomWideBuf_wrong3 : ¬Law (BomWideBuf bom16) (fun a => setTo "decoder" (cls "codecs.utf_16_be_decode") (bomWideBuf bom16 a)) := refutedBy bomWideBuf_iff (bbA, knA) boW
theorem bomWideBuf_wrong4 : ¬Law (BomWideBuf bom16) (fun a => argF "codecs.utf_16_ex_decode" (·.take 3) (bomWideBuf bom16 a)) := refutedBy bomWideBuf_iff (bbA, knA) boW
theorem bomWideBuf_wrong5 : ¬Law (BomWideBuf bom16) (fun a => andV (V.list [st "a", .int 4, .int (-1)]) (bomWideBuf bom16 a)) := refutedBy bomWideBuf_iff (bbA, knA) boW
theorem bomWideBuf_wrong6 : ¬Law (BomWideBuf bom16) (fun a => passL "UnicodeDecodeError" (bomWideBuf bom16 a)) := refutedBy bomWideBuf_iff (bbA, knA) (boW [("codecs.utf_16_ex_decode", [bomP [st "a", .int 2, .int 0]])])
/-- It may still come. -/
theorem bomWideBuf_wrong7 : ¬Law (BomWideBuf bom16) (fun a => fail (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'utf-16' codec can't decode bytes in position 0-1: Stream does not start with BOM"))) := refutedBy bomWideBuf_iff (bbA, knA) (boW [("codecs.utf_16_ex_decode", [bomP [st "", .int 1, .int 0]])])
theorem bomWideBuf_wrong8 : ¬Law (BomWideBuf bom16) (fun a => bomWideBuf bom16 ({ a.1 with errors := st "ignore" }, a.2)) := refutedBy bomWideBuf_iff (bbA, knA) boW
/-- A memoryview is a TypeError. -/
theorem bomWideBuf_wrong9 : ¬Law (BomWideBuf bom16) (fun a => bomWideBuf bom16 (a.1, noView a.2)) := refutedBy bomWideBuf_iff ({ bbA with input := .obj 7 }, knA) noMark
/-- An object without a buffer is a UnicodeDecodeError. -/
theorem bomWideBuf_wrong10 : ¬Law (BomWideBuf bom16) (fun a => bomWideBuf bom16 (a.1, allView a.2)) := refutedBy bomWideBuf_iff ({ bbA with input := .obj 9 }, knA) noMark
theorem bomWideDec_wrong1 : ¬Law (BomWideDec bom16) (fun a => andV (V.list [bz "s", .int 0]) (bomWideDec bom16 a)) := refutedBy bomWideDec_iff me1 boL
theorem bomWideDec_wrong2 : ¬Law (BomWideDec bom16) (fun a => andV (V.list [bz "s", .int 2]) (bomWideDec bom16 a)) := refutedBy bomWideDec_iff me1 boL
theorem bomWideDec_wrong3 : ¬Law (BomWideDec bom16) (fun a => fn "codecs.BufferedIncrementalDecoder.getstate" [a]) := refutedBy bomWideDec_iff me1 boL
theorem bomWideDec_wrong4 : ¬Law (BomWideDec bom16) (fun a => andV (V.list [bz "s", .int 1]) (bomWideDec bom16 a)) := refutedBy bomWideDec_iff me1 boW
theorem bomWideDec_wrong5 : ¬Law (BomWideDec bom16) (fun a => bomWideDec bom32 a) := refutedBy bomWideDec_iff me1 (boW [] [("decoder", .ok (cls "codecs.utf_16_be_decode")), ("byteorder", txt "big")])
theorem bomWideSet_wrong1 : ¬Law (BomWideSet bom16) (fun a => bomWideSet bom32 a) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomWideSet_wrong2 : ¬Law (BomWideSet bom16) (fun a => setTo "decoder" .none (bomWideSet bom16 a)) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomWideSet_wrong3 : ¬Law (BomWideSet bom16) (fun a => setTo "decoder" (cls "codecs.utf_16_be_decode") (bomWideSet bom16 a)) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomWideSet_wrong4 : ¬Law (BomWideSet bom16) (fun a => setTo "decoder" (cls "codecs.utf_16_le_decode") (bomWideSet bom16 a)) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 1]) boW
theorem bomWideSet_wrong5 : ¬Law (BomWideSet bom16) (fun a => setTo "decoder" (cls "codecs.utf_16_le_decode") (bomWideSet bom16 a)) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 2]) boW
theorem bomWideSet_wrong6 : ¬Law (BomWideSet bom16) (fun a => setTo "decoder" (cls "codecs.utf_16_le_decode") (bomWideSet bom16 a)) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 0]) boBig
theorem bomWideSet_wrong7 : ¬Law (BomWideSet bom16) (fun a => sk "codecs.BufferedIncrementalDecoder.setstate" (bomWideSet bom16 a)) := refutedBy bomWideSet_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomWideWrite_wrong1 : ¬Law (BomWideWrite bom16) (fun a => bomWideWrite bom32 a) := refutedBy bomWideWrite_iff ({ bsA with input := st "ab" }) boW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
