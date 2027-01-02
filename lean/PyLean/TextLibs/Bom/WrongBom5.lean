import PyLean.TextLibs.Bom.WrongBom

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py: wrong functions that the laws of Bom/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem bomWideWrite_wrong2 : ¬Law (BomWideWrite bom16) (fun a => ns "encoder" (bomWideWrite bom16 a)) := refutedBy bomWideWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomWideWrite_wrong3 : ¬Law (BomWideWrite bom16) (fun a => setTo "encoder" (cls "codecs.utf_16_be_encode") (bomWideWrite bom16 a)) := refutedBy bomWideWrite_iff ({ bsA with input := st "ab" }) boW
/-- The first member only -/
theorem bomWideWrite_wrong4 : ¬Law (BomWideWrite bom16) (fun a => andV (bz "xa") (bomWideWrite bom16 a)) := refutedBy bomWideWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomWideWrite_wrong5 : ¬Law (BomWideWrite bom16) (fun a => bomWideWrite bom16 { a with errors := some (st "ignore") }) := refutedBy bomWideWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomWideWrite_wrong6 : ¬Law (BomWideWrite bom16) (fun a => fn "codecs.utf_16_encode" [a.input, st "strict"]) := refutedBy bomWideWrite_iff ({ bsA with input := st "ab" }) boL
theorem bomWideRead_wrong1 : ¬Law (BomWideRead bom16) (fun a => bomWideRead bom32 a) := refutedBy bomWideRead_iff (bsA, knA) boW
theorem bomWideRead_wrong2 : ¬Law (BomWideRead bom16) (fun a => ns "decode" (bomWideRead bom16 a)) := refutedBy bomWideRead_iff (bsA, knA) boW
theorem bomWideRead_wrong3 : ¬Law (BomWideRead bom16) (fun a => setTo "decode" (cls "codecs.utf_16_be_decode") (bomWideRead bom16 a)) := refutedBy bomWideRead_iff (bsA, knA) boW
theorem bomWideRead_wrong4 : ¬Law (BomWideRead bom16) (fun a => argF "codecs.utf_16_ex_decode" (fun l => l.take 3 ++ [.bool true]) (bomWideRead bom16 a)) := refutedBy bomWideRead_iff (bsA, knA) boW
theorem bomWideRead_wrong5 : ¬Law (BomWideRead bom16) (fun a => bomWideRead bom16 ({ a.1 with errors := some (st "ignore") }, a.2)) := refutedBy bomWideRead_iff (bsA, knA) boW
theorem bomWideRead_wrong6 : ¬Law (BomWideRead bom16) (fun a => passL "UnicodeDecodeError" (bomWideRead bom16 a)) := refutedBy bomWideRead_iff (bsA, knA) (boW [("codecs.utf_16_ex_decode", [bomP [st "a", .int 2, .int 0]])])
/-- A memoryview is a TypeError. -/
theorem bomWideRead_wrong7 : ¬Law (BomWideRead bom16) (fun a => bomWideRead bom16 (a.1, noView a.2)) := refutedBy bomWideRead_iff ({ bsA with input := .obj 7 }, knA) noMark
/-- A released memoryview is a UnicodeDecodeError. -/
theorem bomWideRead_wrong8 : ¬Law (BomWideRead bom16) (fun a => bomWideRead bom16 (a.1, allView a.2)) := refutedBy bomWideRead_iff ({ bsA with input := .obj 8 }, knA) noMark
/-- Another name of the type -/
theorem bomWideRead_wrong9 : ¬Law (BomWideRead bom16) (fun a => bomWideRead bom16 (a.1, { a.2 with name := fun _ => cs "object" })) := refutedBy bomWideRead_iff ({ bsA with input := .obj 9 }, knA) noMark
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
