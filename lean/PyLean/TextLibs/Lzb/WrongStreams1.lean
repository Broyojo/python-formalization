import PyLean.TextLibs.Lzb.WrongStreams

/-! Lib/compression/_common/_streams.py: wrong functions that the laws of Lzb/Streams.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzOpen_wrong1 : ¬Law LzOpen (fun a => return .none) := refutedBy lzOpen_iff me1 (lzSW [] [("closed", yes)])
theorem lzOpen_wrong2 : ¬Law LzOpen (fun a => fail (valueX (cs "I/O operation on closed file."))) := refutedBy lzOpen_iff me1 (lzSW [] [("closed", yes)])
theorem lzOpen_wrong3 : ¬Law LzOpen (fun a => fail (typeX (cs "I/O operation on closed file"))) := refutedBy lzOpen_iff me1 (lzSW [] [("closed", yes)])
theorem lzOpen_wrong4 : ¬Law LzOpen (fun a => andV a (lzOpen a)) := refutedBy lzOpen_iff me1 lzSW
theorem lzMay_wrong1 : ¬Law (LzMay "readable" "T") (fun a => return .none) := refutedBy lzMay_iff me1 (lzSW [("readable", [no])])
theorem lzMay_wrong2 : ¬Law (LzMay "readable" "T") (fun a => lzMay "readable" "U" a) := refutedBy lzMay_iff me1 (lzSW [("readable", [no])])
theorem lzMay_wrong3 : ¬Law (LzMay "readable" "T") (fun a => fail (valueX (cs "T"))) := refutedBy lzMay_iff me1 (lzSW [("readable", [no])])
theorem lzMay_wrong4 : ¬Law (LzMay "readable" "T") (fun a => lzMay "writable" "T" a) := refutedBy lzMay_iff me1 (lzSW [("readable", [no])])
theorem lzMay_wrong5 : ¬Law (LzMay "readable" "T") (fun a => andV (.bool true) (lzMay "readable" "T" a)) := refutedBy lzMay_iff me1 lzSW
theorem lzMaySeek_wrong1 : ¬Law LzMaySeek (fun a => lzMay "readable" "Seeking is only supported on files open for reading" a) := refutedBy lzMaySeek_iff me1 (lzSW [("seekable", [no])])
/-- It is readable first. -/
theorem lzMaySeek_wrong2 : ¬Law LzMaySeek (fun a => lzMay "seekable" "The underlying file object does not support seeking" a) := refutedBy lzMaySeek_iff me1 (lzSW [("seekable", [no])])
theorem lzMaySeek_wrong3 : ¬Law LzMaySeek (fun a => passL "UnsupportedOperation" (lzMaySeek a)) := refutedBy lzMaySeek_iff me1 (lzSW [("seekable", [no])])
theorem lzMaySeek_wrong4 : ¬Law LzMaySeek (fun a => fail (lzNotX "Seeking is only supported on files open for reading")) := refutedBy lzMaySeek_iff me1 (lzSW [("seekable", [no])])
theorem lzMaySeek_wrong5 : ¬Law LzMaySeek (fun a => hear "readable" yes (lzMaySeek a)) := refutedBy lzMaySeek_iff me1 (lzSW [("readable", [no])])
theorem lzYes_wrong1 : ¬Law LzYes (fun a => return .bool false) := refutedBy lzYes_iff me1 lzSW
theorem lzYes_wrong2 : ¬Law LzYes (fun a => return .none) := refutedBy lzYes_iff me1 lzSW
theorem lzYes_wrong3 : ¬Law LzYes (fun a => return .int 1) := refutedBy lzYes_iff me1 lzSW
theorem lzYes_wrong4 : ¬Law LzYes (fun a => me a "readable") := refutedBy lzYes_iff me1 lzSW
theorem lzMake_wrong1 : ¬Law LzMake (fun a => lzMake { a with args := [] }) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
theorem lzMake_wrong2 : ¬Law LzMake (fun a => lzMake { a with trailing := some (cls "OSError") }) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
theorem lzMake_wrong3 : ¬Law LzMake (fun a => setTo "_eof" (.bool true) (lzMake a)) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
theorem lzMake_wrong4 : ¬Law LzMake (fun a => setTo "_size" (.int 0) (lzMake a)) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
theorem lzMake_wrong5 : ¬Law LzMake (fun a => ns "_pos" (lzMake a)) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
theorem lzMake_wrong6 : ¬Law LzMake (fun a => setTo "_fp" .none (lzMake a)) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
/-- The first decoder is made here. -/
theorem lzMake_wrong7 : ¬Law LzMake (fun a => ns "_decompressor" (lzMake a)) := refutedBy lzMake_iff lzB (lzSW [("", [o 13])])
theorem lzEnd_wrong1 : ¬Law LzEnd (fun a => ns "_decompressor" (lzEnd a)) := refutedBy lzEnd_iff me1 (lzSW [("RawIOBase.close", [nn]), ("close", [o 40])])
theorem lzEnd_wrong2 : ¬Law LzEnd (fun a => sk "RawIOBase.close" (lzEnd a)) := refutedBy lzEnd_iff me1 (lzSW [("RawIOBase.close", [nn]), ("close", [o 40])])
theorem lzEnd_wrong3 : ¬Law LzEnd (fun a => andV a (lzEnd a)) := refutedBy lzEnd_iff me1 (lzSW [("RawIOBase.close", [nn]), ("close", [o 40])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
