import PyLean.TextLibs.Pty.WrongTypes

/-! Lib/pathlib/types.py: wrong functions that the laws of Pty/Types.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ptyCopy_wrong2 : ¬Law PtyCopy (fun a => sk "ensure_distinct_paths" (ptyCopy a)) := refutedBy ptyCopy_iff ptC ptyW
/-- Not a new path -/
theorem ptyCopy_wrong3 : ¬Law PtyCopy (fun a => andV a.target (ptyCopy a)) := refutedBy ptyCopy_iff ptC ptyW
theorem ptyCopy_wrong4 : ¬Law PtyCopy (fun a => argF "ensure_distinct_paths" (·.reverse) (ptyCopy a)) := refutedBy ptyCopy_iff ptC ptyW
theorem ptyCopyInto_wrong1 : ¬Law PtyCopyInto (fun a => nk "copy" (ptyCopyInto a)) := refutedBy ptyCopyInto_iff ptC ptyW
theorem ptyCopyInto_wrong2 : ¬Law PtyCopyInto (fun a => me a.self "copy" [a.target] a.kw) := refutedBy ptyCopyInto_iff ptC ptyW
theorem ptyCopyInto_wrong3 : ¬Law PtyCopyInto (fun a => argF "/" (·.reverse) (ptyCopyInto a)) := refutedBy ptyCopyInto_iff ptC ptyW
theorem ptyCopyInto_wrong4 : ¬Law PtyCopyInto (fun a => passL "ValueError" (ptyCopyInto a)) := refutedBy ptyCopyInto_iff ptC (ptyW [] [("name", .ok (st ""))])
theorem ptyWriteB_wrong1 : ¬Law PtyWriteB (fun a => argM "write" (fun _ => [bz "ab"]) (ptyWriteB a)) := refutedBy ptyWriteB_iff (me1, bz "ab") ptyW
theorem ptyWriteB_wrong2 : ¬Law PtyWriteB (fun a => sk "memoryview" (ptyWriteB a)) := refutedBy ptyWriteB_iff (me1, bz "ab") ptyW
theorem ptyWriteB_wrong3 : ¬Law PtyWriteB (fun a => argK "vfsopen" (fun _ => [(cs "mode", st "ab")]) (ptyWriteB a)) := refutedBy ptyWriteB_iff (me1, bz "ab") ptyW
/-- The file is cut before the data is looked at. -/
theorem ptyWriteB_wrong4 : ¬Law PtyWriteB (fun a => do let f ← fn "vfsopen" [a.1] [(cs "mode", st "wb")]; let m ← fn "memoryview" [a.2]; Cs.withV f fun g => me g "write" [m]) := refutedBy ptyWriteB_iff (me1, bz "ab") ptyW
theorem ptyWriteB_wrong5 : ¬Law PtyWriteB (fun a => andV .none (ptyWriteB a)) := refutedBy ptyWriteB_iff (me1, bz "ab") ptyW
theorem ptyWriteT_wrong1 : ¬Law PtyWriteT (fun a => ptyWriteT { a with errors := some (st "strict") }) := refutedBy ptyWriteT_iff ptP ptyW
theorem ptyWriteT_wrong2 : ¬Law PtyWriteT (fun a => ptyWriteT { a with newline := some (st "") }) := refutedBy ptyWriteT_iff ptP ptyW
theorem ptyWriteT_wrong3 : ¬Law PtyWriteT (fun a => ptyWriteT { a with encoding := some (st "utf-8") }) := refutedBy ptyWriteT_iff ptP ptyW
theorem ptyWriteT_wrong4 : ¬Law PtyWriteT (fun a => sk "text_encoding" (ptyWriteT a)) := refutedBy ptyWriteT_iff ptP ptyW
theorem ptyWriteT_wrong5 : ¬Law PtyWriteT (fun a => passL "TypeError" (ptyWriteT a)) := refutedBy ptyWriteT_iff ({ ptP with data := bz "ab" }) ptyW
theorem ptyWriteT_wrong6 : ¬Law PtyWriteT (fun a => andV .none (ptyWriteT a)) := refutedBy ptyWriteT_iff ptP ptyW
theorem ptyCopyFrom_wrong1 : ¬Law PtyCopyFrom (fun a => ptyCopyFrom (a.1, a.2.1, some (.bool false))) := refutedBy ptyCopyFrom_iff (me1, .obj 61, none) plW
theorem ptyCopyFrom_wrong2 : ¬Law PtyCopyFrom (fun a => ptyCopyFrom (a.2.1, a.1, a.2.2)) := refutedBy ptyCopyFrom_iff (me1, .obj 61, none) plW
theorem ptyCopyFrom_wrong3 : ¬Law PtyCopyFrom (fun a => sk "mkdir" (ptyCopyFrom a)) := refutedBy ptyCopyFrom_iff (me1, .obj 61, none) plW
theorem ptyCopyFrom_wrong4 : ¬Law PtyCopyFrom (fun a => sk "ensure_different_files" (ptyCopyFrom a)) := refutedBy ptyCopyFrom_iff (me1, .obj 61, none) plW
theorem ptyCopyFrom_wrong5 : ¬Law PtyCopyFrom (fun a => argF "copyfileobj" (·.reverse) (ptyCopyFrom a)) := refutedBy ptyCopyFrom_iff (me1, .obj 61, none) plW
theorem ptyCopyFrom_wrong6 : ¬Law PtyCopyFrom (fun a => sk "symlink_to" (ptyCopyFrom a)) := refutedBy ptyCopyFrom_iff (me1, .obj 61, some (.bool false)) plW
theorem ptyCopyFrom_wrong7 : ¬Law PtyCopyFrom (fun a => argM "symlink_to" (·.take 1) (ptyCopyFrom a)) := refutedBy ptyCopyFrom_iff (me1, .obj 61, some (.bool false)) plW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
