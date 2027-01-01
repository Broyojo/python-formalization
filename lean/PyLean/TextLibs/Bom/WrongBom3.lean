import PyLean.TextLibs.Bom.WrongBom

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py: wrong functions that the laws of Bom/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem bomDecState_wrong3 : ¬Law BomDecState (fun a => andV (V.list [bz "s", .int 0]) (bomDecState a)) := refutedBy bomDecState_iff me1 boW
theorem bomDecPut_wrong1 : ¬Law BomDecPut (fun a => setTo "first" (.int 1) (bomDecPut a)) := refutedBy bomDecPut_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomDecPut_wrong2 : ¬Law BomDecPut (fun a => sk "codecs.BufferedIncrementalDecoder.setstate" (bomDecPut a)) := refutedBy bomDecPut_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomDecPut_wrong3 : ¬Law BomDecPut (fun a => argF "codecs.BufferedIncrementalDecoder.setstate" (fun _ => [me1, bz "s"]) (bomDecPut a)) := refutedBy bomDecPut_iff (me1, V.list [bz "s", .int 0]) boW
theorem bomDecPut_wrong4 : ¬Law BomDecPut (fun a => passL "IndexError" (bomDecPut a)) := refutedBy bomDecPut_iff (me1, V.list [bz "s"]) boW
theorem bomWrite_wrong1 : ¬Law BomWrite (fun a => ns "encode" (bomWrite a)) := refutedBy bomWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomWrite_wrong2 : ¬Law BomWrite (fun a => do let _ ← sets a.self "encode" (cls "codecs.utf_8_encode"); fn "codecs.utf_8_encode" [a.input, st "strict"]) := refutedBy bomWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomWrite_wrong3 : ¬Law BomWrite (fun a => bomWrite { a with errors := some (st "ignore") }) := refutedBy bomWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomWrite_wrong4 : ¬Law BomWrite (fun a => setTo "encode" (cls "encode") (bomWrite a)) := refutedBy bomWrite_iff ({ bsA with input := st "ab" }) boW
theorem bomRead_wrong1 : ¬Law BomRead (fun a => ns "decode" (bomRead a)) := refutedBy bomRead_iff bsA boW
theorem bomRead_wrong2 : ¬Law BomRead (fun a => bomReadOn a (st "strict")) := refutedBy bomRead_iff bsA boW
theorem bomRead_wrong3 : ¬Law BomRead (fun a => bomRead { a with errors := some (st "ignore") }) := refutedBy bomRead_iff bsA boW
theorem bomRead_wrong4 : ¬Law BomRead (fun a => bomReadOn a (st "strict")) := refutedBy bomRead_iff ({ bsA with input := bytesV [239, 187] }) boW
theorem bomRead_wrong5 : ¬Law BomRead (fun a => return V.list [st "", .int 0]) := refutedBy bomRead_iff ({ bsA with input := bz "a" }) boW
/-- final is not given here. -/
theorem bomRead_wrong6 : ¬Law BomRead (fun a => argF "codecs.utf_8_decode" (· ++ [.bool true]) (bomRead a)) := refutedBy bomRead_iff bsA boW
theorem bomWide_wrong1 : ¬Law (BomWide bom16) (fun a => bomWide bom32 a) := refutedBy bomWide_iff (bz "ab", none) boW
theorem bomWide_wrong2 : ¬Law (BomWide bom16) (fun a => bomWide bom16 (a.1, some (st "ignore"))) := refutedBy bomWide_iff (bz "ab", none) boW
theorem bomWide_wrong3 : ¬Law (BomWide bom16) (fun a => argF "codecs.utf_16_decode" (·.take 2) (bomWide bom16 a)) := refutedBy bomWide_iff (bz "ab", none) boW
theorem bomWide_wrong4 : ¬Law (BomWide bom16) (fun a => andV (st "a") (bomWide bom16 a)) := refutedBy bomWide_iff (bz "ab", none) boW
theorem bomWideInc_wrong1 : ¬Law (BomWideInc bom16) (fun a => bomWideInc bom32 a) := refutedBy bomWideInc_iff biA boW
theorem bomWideInc_wrong2 : ¬Law (BomWideInc bom16) (fun a => ns "encoder" (bomWideInc bom16 a)) := refutedBy bomWideInc_iff biA boW
theorem bomWideInc_wrong3 : ¬Law (BomWideInc bom16) (fun a => bomWideInc bom16 a >>= fun _ => return V.list [bz "xa", .int 1]) := refutedBy bomWideInc_iff biA boW
theorem bomWideInc_wrong4 : ¬Law (BomWideInc bom16) (fun a => setTo "encoder" (cls "codecs.utf_16_be_encode") (bomWideInc bom16 a)) := refutedBy bomWideInc_iff biA boW
theorem bomWideInc_wrong5 : ¬Law (BomWideInc bom16) (fun a => setTo "encoder" (cls "codecs.utf_16_le_encode") (bomWideInc bom16 a)) := refutedBy bomWideInc_iff biA boBig
/-- A second mark -/
theorem bomWideInc_wrong6 : ¬Law (BomWideInc bom16) (fun a => do let r ← fn "codecs.utf_16_encode" [a.input, st "strict"]; lift (itemAt r 0)) := refutedBy bomWideInc_iff biA boL
theorem bomWideState_wrong1 : ¬Law BomWideState (fun a => return .int 0) := refutedBy bomWideState_iff me1 boW
theorem bomWideState_wrong2 : ¬Law BomWideState (fun a => return .int 1) := refutedBy bomWideState_iff me1 boW
theorem bomWideState_wrong3 : ¬Law BomWideState (fun a => return .int 2) := refutedBy bomWideState_iff me1 boL
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
