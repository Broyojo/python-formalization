import PyLean.TextLibs.Bom.WrongBom

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py: wrong functions that the laws of Bom/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem bomInit_wrong1 : ¬Law (BomInit "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => bomInit "codecs.IncrementalEncoder" "first" (.int 0) a) := refutedBy bomInit_iff (me1, none) boW
theorem bomInit_wrong2 : ¬Law (BomInit "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => bomInit "codecs.IncrementalEncoder" "first" (.int 1) (a.1, some (st "replace"))) := refutedBy bomInit_iff (me1, none) boW
theorem bomInit_wrong3 : ¬Law (BomInit "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => bomInit "codecs.IncrementalDecoder" "first" (.int 1) a) := refutedBy bomInit_iff (me1, none) boW
theorem bomInit_wrong4 : ¬Law (BomInit "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => bomInit "codecs.IncrementalEncoder" "encoder" (.int 1) a) := refutedBy bomInit_iff (me1, none) boW
theorem bomWriter_wrong1 : ¬Law (BomWriter "encoder") (fun a => bomWriter "encoder" (a.1, .none, a.2.2)) := refutedBy bomWriter_iff (me1, .obj 5, none) boW
theorem bomWriter_wrong2 : ¬Law (BomWriter "encoder") (fun a => bomWriter "encoder" (a.1, a.2.1, some (st "ignore"))) := refutedBy bomWriter_iff (me1, .obj 5, none) boW
theorem bomWriter_wrong3 : ¬Law (BomWriter "encoder") (fun a => ns "encoder" (bomWriter "encoder" a)) := refutedBy bomWriter_iff (me1, .obj 5, none) boW
theorem bomWriter_wrong4 : ¬Law (BomWriter "encoder") (fun a => bomWriter "decoder" a) := refutedBy bomWriter_iff (me1, .obj 5, none) boW
theorem bomEarly_wrong1 : ¬Law (BomEarly "encoder") (fun a => bomEarly "encoder" (a.1, .none, a.2.2)) := refutedBy bomEarly_iff (me1, .obj 5, none) boW
theorem bomEarly_wrong2 : ¬Law (BomEarly "encoder") (fun a => bomEarly "encoder" (a.1, a.2.1, some (st "ignore"))) := refutedBy bomEarly_iff (me1, .obj 5, none) boW
theorem bomEarly_wrong3 : ¬Law (BomEarly "encoder") (fun a => ns "encoder" (bomEarly "encoder" a)) := refutedBy bomEarly_iff (me1, .obj 5, none) boW
/-- The attribute is set first. -/
theorem bomEarly_wrong4 : ¬Law (BomEarly "encoder") (fun a => bomWriter "encoder" a) := refutedBy bomEarly_iff (me1, .obj 5, none) boW
theorem bomReset_wrong1 : ¬Law (BomReset "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => bomReset "codecs.IncrementalEncoder" "first" (.int 0) a) := refutedBy bomReset_iff me1 boW
theorem bomReset_wrong2 : ¬Law (BomReset "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => sk "codecs.IncrementalEncoder.reset" (bomReset "codecs.IncrementalEncoder" "first" (.int 1) a)) := refutedBy bomReset_iff me1 boW
theorem bomReset_wrong3 : ¬Law (BomReset "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => ns "first" (bomReset "codecs.IncrementalEncoder" "first" (.int 1) a)) := refutedBy bomReset_iff me1 boW
theorem bomReset_wrong4 : ¬Law (BomReset "codecs.IncrementalEncoder" "first" (.int 1)) (fun a => andV a (bomReset "codecs.IncrementalEncoder" "first" (.int 1) a)) := refutedBy bomReset_iff me1 boW
theorem bomClear_wrong1 : ¬Law (BomClear "codecs.StreamReader" "decode") (fun a => bomClear "codecs.StreamReader" "encode" a) := refutedBy bomClear_iff me1 boW
theorem bomClear_wrong2 : ¬Law (BomClear "codecs.StreamReader" "decode") (fun a => sk "codecs.StreamReader.reset" (bomClear "codecs.StreamReader" "decode" a)) := refutedBy bomClear_iff me1 boW
theorem bomClear_wrong3 : ¬Law (BomClear "codecs.StreamReader" "decode") (fun a => sk "delattr" (bomClear "codecs.StreamReader" "decode" a)) := refutedBy bomClear_iff me1 boW
theorem bomClear_wrong4 : ¬Law (BomClear "codecs.StreamReader" "decode") (fun a => do let _ ← fn "codecs.StreamReader.reset" [a]; let _ ← fn "delattr" [a, st "decode"]; return .none) := refutedBy bomClear_iff me1 (boW [("delattr", [oops "AttributeError"])])
theorem bomClear_wrong5 : ¬Law (BomClear "codecs.StreamReader" "decode") (fun a => passL "KeyError" (bomClear "codecs.StreamReader" "decode" a)) := refutedBy bomClear_iff me1 (boW [("delattr", [oops "KeyError" ["LookupError"]])])
theorem bomEntry_wrong1 : ¬Law (BomEntry "utf-16") (fun a => bomEntry "utf-32" a) := refutedBy bomEntry_iff () boW
theorem bomEntry_wrong2 : ¬Law (BomEntry "utf-16") (fun a => argK "codecs.CodecInfo" (·.take 3) (bomEntry "utf-16" a)) := refutedBy bomEntry_iff () boW
theorem bomEntry_wrong3 : ¬Law (BomEntry "utf-16") (fun a => argK "codecs.CodecInfo" (·.map fun p => if p.1 = cs "streamreader" then (p.1, cls "StreamWriter") else p) (bomEntry "utf-16" a)) := refutedBy bomEntry_iff () boW
theorem bomEntry_wrong4 : ¬Law (BomEntry "utf-16") (fun a => return .none) := refutedBy bomEntry_iff () boW
/-- Without the mark -/
theorem bomEncode_wrong1 : ¬Law BomEncode (fun a => fn "codecs.utf_8_encode" [a.1, dflt a.2 (st "strict")]) := refutedBy bomEncode_iff (st "ab", none) boW
theorem bomEncode_wrong2 : ¬Law BomEncode (fun a => bomEncode (a.1, some (st "ignore"))) := refutedBy bomEncode_iff (st "ab", none) boW
/-- The length of the input, and not that of the bytes -/
theorem bomEncode_wrong3 : ¬Law BomEncode (fun a => andV (V.list [bytesV (bomT ++ cs "ab"), .int 5]) (bomEncode a)) := refutedBy bomEncode_iff (st "ab", none) boW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
