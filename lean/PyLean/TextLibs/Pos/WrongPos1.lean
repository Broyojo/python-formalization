import PyLean.TextLibs.Pos.WrongPos

/-! Lib/pathlib/_os.py: wrong functions that the laws of Pos/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A small file gives a small size. -/
theorem posBlock_wrong1 : ¬Law (PosBlock) (fun a => (do let r ← fn "os.fstat" [a]; let z ← rd r "st_size"; let _ ← rd (cls "sys") "maxsize"; return z)) := refutedBy posBlock_iff (.int 3) posW
/-- A big file is copied in parts of 8 MiB. -/
theorem posBlock_wrong2 : ¬Law (PosBlock) (fun a => (do let _ ← posBlock a; return .int 8388608)) := refutedBy posBlock_iff (.int 3) (posW [] [("st_size", .ok (.int 8388609))])
/-- The size is 8 MiB when fstat() fails. -/
theorem posBlock_wrong3 : ¬Law (PosBlock) (fun a => (do let _ ← posBlock a; return .int 8388608)) := refutedBy posBlock_iff (.int 3) (posW [("os.fstat", [oops "OSError"])])
/-- There is no limit for 32 bits. -/
theorem posBlock_wrong4 : ¬Law (PosBlock) (fun a => (do let _ ← posBlock a; return .int 2147483648)) := refutedBy posBlock_iff (.int 3) (posW [] [("maxsize", .ok (.int 2147483647)), ("st_size", .ok (.int 2147483648))])
/-- The source is overwritten. -/
theorem posClone_wrong1 : ¬Law (PosClone) (fun a => posClone (a.2, a.1)) := refutedBy posClone_iff (.int 3, .int 4) posW
/-- The answer of ioctl() is given. -/
theorem posClone_wrong2 : ¬Law (PosClone) (fun a => (do let c ← rd (cls "fcntl") "FICLONE"; fn "fcntl.ioctl" [a.2, c, a.1])) := refutedBy posClone_iff (.int 3, .int 4) (posW [("fcntl.ioctl", [.ok (.int 0)])])
theorem posClone_wrong3 : ¬Law (PosClone) (fun a => (do let c ← rd (cls "fcntl") "FICLONE"; let _ ← fn "fcntl.ioctl" [a.2, a.1, c]; return .none)) := refutedBy posClone_iff (.int 3, .int 4) posW
theorem posRange_wrong1 : ¬Law (PosRange) (fun a => posRange (a.2, a.1)) := refutedBy posRange_iff (.int 3, .int 4) posW
/-- Each part is written to the beginning. -/
theorem posRange_wrong2 : ¬Law (PosRange) (fun a => argK "os.copy_file_range" (fun _ => [(cs "offset_dst", .int 0)]) (posRange a)) := refutedBy posRange_iff (.int 3, .int 4) posW
/-- One call is made. -/
theorem posRange_wrong3 : ¬Law (PosRange) (fun a => (do let z ← posBlock a.1; let _ ← fn "os.copy_file_range" [a.1, a.2, z] [(cs "offset_dst", .int 0)]; return .none)) := refutedBy posRange_iff (.int 3, .int 4) posW
theorem posRange_wrong4 : ¬Law (PosRange) (fun a => argK "os.copy_file_range" (fun k => k.map fun p => (cs "offset_src", p.2)) (posRange a)) := refutedBy posRange_iff (.int 3, .int 4) posW
/-- os.sendfile() takes the target first. -/
theorem posSend_wrong1 : ¬Law (PosSend) (fun a => posSend (a.2, a.1)) := refutedBy posSend_iff (.int 3, .int 4) posW
/-- Each part is read from the beginning. -/
theorem posSend_wrong2 : ¬Law (PosSend) (fun a => argF "os.sendfile" (fun l => [l.getD 0 .none, l.getD 1 .none, .int 0, l.getD 3 .none]) (posSend a)) := refutedBy posSend_iff (.int 3, .int 4) posW
/-- One call is made. -/
theorem posSend_wrong3 : ¬Law (PosSend) (fun a => (do let z ← posBlock a.1; let _ ← fn "os.sendfile" [a.2, a.1, .int 0, z]; return .none)) := refutedBy posSend_iff (.int 3, .int 4) posW
/-- The system is not asked. -/
theorem posCopy_wrong1 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => posPlain a.1 a.2) := refutedBy posCopy_iff (.obj 5, .obj 6) posW
/-- The data are copied, not shared. -/
theorem posCopy_wrong2 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => posCopy { posAll with clone := false } a) := refutedBy posCopy_iff (.obj 5, .obj 6) posW
/-- sendfile() is not tried. -/
theorem posCopy_wrong3 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => posCopy { posAll with send := false } a) := refutedBy posCopy_iff (.obj 5, .obj 6) posNone
/-- copy_file_range() is not tried. -/
theorem posCopy_wrong4 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => posCopy { posAll with range := false } a) := refutedBy posCopy_iff (.obj 5, .obj 6) posNone
theorem posCopy_wrong5 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => posCopy posAll (a.2, a.1)) := refutedBy posCopy_iff (.obj 5, .obj 6) posW
/-- The exception has no file names. -/
theorem posCopy_wrong6 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => sk "setattr" (posCopy posAll a)) := refutedBy posCopy_iff (.obj 5, .obj 6) (posW [("_ficlone", [oops "OSError"]), ("errno", [.ok (.int 13)])])
theorem posCopy_wrong7 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => (do let _ ← posCopy posAll a; return .int 2)) := refutedBy posCopy_iff (.obj 5, .obj 6) posNone
/-- Nothing is copied when no copy by the system goes. -/
theorem posCopy_wrong8 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => (do let p ← posFds a.1 a.2; optL p (fun q => do let _ ← posFast posAll q.1 q.2; return V.none) (posPlain a.1 a.2))) := refutedBy posCopy_iff (.obj 5, .obj 6) (posW [("fileno", [.ok (.int 3), .ok (.int 4)]), ("_ficlone", [oops "OSError"]), ("_copy_file_range", [oops "OSError"]), ("_fcopyfile", [oops "OSError"]), ("_sendfile", [oops "OSError"]), ("errno", [.ok (.int 9), .ok (.int 95), .ok (.int 18), .ok (.int 88)])])
/-- A part has 1024 bytes. -/
theorem posCopy_wrong9 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => argM "read" (fun _ => [.int 1024]) (posCopy posAll a)) := refutedBy posCopy_iff (.obj 5, .obj 6) (posW [("fileno", [oops "ValueError"])])
/-- A file without a descriptor is an error. -/
theorem posCopy_wrong10 : ¬Law (fun a : V × V => PosCopy posAll a) (fun a => (do let _ ← me a.1 "fileno"; let _ ← me a.2 "fileno"; return V.none)) := refutedBy posCopy_iff (.obj 5, .obj 6) (posW [("fileno", [oops "ValueError"])])
/-- The method is looked up in the object, not in its class. -/
theorem posReader_wrong1 : ¬Law (PosReader) (fun a => me a "__open_reader__") := refutedBy posReader_iff (.obj 5) posW
theorem posReader_wrong2 : ¬Law (PosReader) (fun a => posSpecial "__open_reader__" "" " can't be opened for writing" a []) := refutedBy posReader_iff (.obj 5) (posW [] [("__open_reader__", oops "AttributeError")])
theorem posReader_wrong3 : ¬Law (PosReader) (fun a => posSpecial "__open_writer__" "" " can't be opened for reading" a []) := refutedBy posReader_iff (.obj 5) posW
/-- The mode is not handed on. -/
theorem posWriter_wrong1 : ¬Law (PosWriter) (fun a => posSpecial "__open_writer__" "" " can't be opened for writing" a.1 []) := refutedBy posWriter_iff (.obj 5, st "w") posW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
