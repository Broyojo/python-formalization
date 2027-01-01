import PyLean.TextLibs.Bom.WrongBom

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py: wrong functions that the laws of Bom/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem bomEncode_wrong4 : ¬Law BomEncode (fun a => andV (bytesV (bomT ++ cs "ab")) (bomEncode a)) := refutedBy bomEncode_iff (st "ab", none) boW
theorem bomDecode_wrong1 : ¬Law BomDecode (fun a => bomDecode (a.1, some (st "ignore"))) := refutedBy bomDecode_iff (bomI, none) boW
/-- The mark is not taken away. -/
theorem bomDecode_wrong2 : ¬Law BomDecode (fun a => do let r ← fn "codecs.utf_8_decode" [a.1, st "strict", .bool true]; return r) := refutedBy bomDecode_iff (bomI, none) boW
/-- It is not counted. -/
theorem bomDecode_wrong3 : ¬Law BomDecode (fun a => do let r ← fn "codecs.utf_8_decode" [bz "ab", st "strict", .bool true]; return r) := refutedBy bomDecode_iff (bomI, none) boW
theorem bomDecode_wrong4 : ¬Law BomDecode (fun a => argF "codecs.utf_8_decode" (·.take 2) (bomDecode a)) := refutedBy bomDecode_iff (bomI, none) boW
theorem bomDecode_wrong5 : ¬Law BomDecode (fun a => do let r ← fn "codecs.utf_8_decode" [bz "b", st "strict", .bool true]; return r) := refutedBy bomDecode_iff (bz "ab", none) boW
theorem bomIncEnc_wrong1 : ¬Law BomIncEnc (fun a => fn "codecs.utf_8_encode" [a.input, st "strict"]) := refutedBy bomIncEnc_iff biA boW
theorem bomIncEnc_wrong2 : ¬Law BomIncEnc (fun a => ns "first" (bomIncEnc a)) := refutedBy bomIncEnc_iff biA boW
theorem bomIncEnc_wrong3 : ¬Law BomIncEnc (fun a => andV (bz "ab") (bomIncEnc a)) := refutedBy bomIncEnc_iff biA boW
theorem bomIncEnc_wrong4 : ¬Law BomIncEnc (fun a => setTo "first" .none (bomIncEnc a)) := refutedBy bomIncEnc_iff biA boW
/-- A second mark -/
theorem bomIncEnc_wrong5 : ¬Law BomIncEnc (fun a => bomJoin a.input (st "strict")) := refutedBy bomIncEnc_iff biA boL
theorem bomState_wrong1 : ¬Law BomState (fun a => return .int 1) := refutedBy bomState_iff me1 boW
theorem bomState_wrong2 : ¬Law BomState (fun a => return .bool true) := refutedBy bomState_iff me1 boW
theorem bomState_wrong3 : ¬Law BomState (fun a => rd a "errors") := refutedBy bomState_iff me1 boW
theorem bomState_wrong4 : ¬Law BomState (fun a => return .int 0) := refutedBy bomState_iff me1 boW
theorem bomPut_wrong1 : ¬Law BomPut (fun a => setTo "first" (.int 1) (bomPut a)) := refutedBy bomPut_iff (me1, .int 0) boW
theorem bomPut_wrong2 : ¬Law BomPut (fun a => ns "first" (bomPut a)) := refutedBy bomPut_iff (me1, .int 0) boW
theorem bomPut_wrong3 : ¬Law BomPut (fun a => andV a.2 (bomPut a)) := refutedBy bomPut_iff (me1, .int 0) boW
theorem bomBuffer_wrong1 : ¬Law BomBuffer (fun a => bomPlain a) := refutedBy bomBuffer_iff bbA boW
theorem bomBuffer_wrong2 : ¬Law BomBuffer (fun a => ns "first" (bomBuffer a)) := refutedBy bomBuffer_iff bbA boW
theorem bomBuffer_wrong3 : ¬Law BomBuffer (fun a => bomBuffer { a with errors := st "ignore" }) := refutedBy bomBuffer_iff bbA boW
theorem bomBuffer_wrong4 : ¬Law BomBuffer (fun a => bomBuffer { a with final := .bool true }) := refutedBy bomBuffer_iff bbA boW
/-- The mark is not counted. -/
theorem bomBuffer_wrong5 : ¬Law BomBuffer (fun a => do let _ ← sets a.self "first" (.int 0); let r ← fn "codecs.utf_8_decode" [bz "ab", a.errors, a.final]; return r) := refutedBy bomBuffer_iff bbA boW
/-- It waits for more. -/
theorem bomBuffer_wrong6 : ¬Law BomBuffer (fun a => bomPlain a) := refutedBy bomBuffer_iff ({ bbA with input := bytesV [239] }) boW
theorem bomBuffer_wrong7 : ¬Law BomBuffer (fun a => return V.list [st "", .int 0]) := refutedBy bomBuffer_iff ({ bbA with input := bz "a" }) boW
theorem bomBuffer_wrong8 : ¬Law BomBuffer (fun a => do let _ ← sets a.self "first" (.int 0); let r ← fn "codecs.utf_8_decode" [bz "ab", a.errors, a.final]; return r) := refutedBy bomBuffer_iff bbA boL
theorem bomDecState_wrong1 : ¬Law BomDecState (fun a => fn "codecs.BufferedIncrementalDecoder.getstate" [a]) := refutedBy bomDecState_iff me1 boW
theorem bomDecState_wrong2 : ¬Law BomDecState (fun a => andV (V.list [bz "", .int 1]) (bomDecState a)) := refutedBy bomDecState_iff me1 boW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
