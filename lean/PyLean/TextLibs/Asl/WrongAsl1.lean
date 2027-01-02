import PyLean.TextLibs.Asl.WrongAsl

/-! Lib/_apple_support.py: wrong functions that the laws of Asl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The two levels are exchanged. -/
theorem aslInit_wrong1 : ¬Law (AslInit) (fun a => aslInit (a.1, a.2.2, a.2.1)) := refutedBy aslInit_iff (.obj 5, .int 1, .int 2) aslW
/-- The handler of errors is lost. -/
theorem aslInit_wrong2 : ¬Law (AslInit) (fun a => argK "SystemLog" (fun _ => []) (aslInit a)) := refutedBy aslInit_iff (.obj 5, .int 1, .int 2) aslW
/-- Only sys.stdout is replaced. -/
theorem aslInit_wrong3 : ¬Law (AslInit) (fun a => ns "stderr" (aslInit a)) := refutedBy aslInit_iff (.obj 5, .int 1, .int 2) aslW
/-- The errors of sys.stdout are taken. -/
theorem aslInit_wrong4 : ¬Law (AslInit) (fun a => (do let e ← rd aslSys "stdout"; let r ← rd e "errors"; let o ← fn "SystemLog" [a.1, a.2.1] [(cs "errors", r)]; let _ ← sets aslSys "stdout" o; return .none)) := refutedBy aslInit_iff (.obj 5, .int 1, .int 2) aslW
/-- An encoding that was given is not used. -/
theorem aslMake_wrong1 : ¬Law (AslMake) (fun a => aslMake { a with kw := [] }) := refutedBy aslMake_iff (⟨.obj 5, .obj 6, .int 1, [(cs "encoding", st "ascii")]⟩) aslW
/-- There is no line_buffering. -/
theorem aslMake_wrong2 : ¬Law (AslMake) (fun a => (do let l ← fn "LogStream" [a.write, a.level] []; let _ ← fn "super().__init__" [l] a.kw; return .none)) := refutedBy aslMake_iff (⟨.obj 5, .obj 6, .int 1, [(cs "encoding", st "ascii")]⟩) aslW
theorem aslMake_wrong3 : ¬Law (AslMake) (fun a => aslMake { a with level := a.write, write := a.level }) := refutedBy aslMake_iff (⟨.obj 5, .obj 6, .int 1, [(cs "encoding", st "ascii")]⟩) aslW
theorem aslMake_wrong4 : ¬Law (AslMake) (fun a => (do let l ← fn "LogStream" [a.write, a.level] []; let _ ← fn "super().__init__" [l] (aslDefault (aslDefault a.kw "encoding" (st "utf-8")) "line_buffering" (.bool true)); return .none)) := refutedBy aslMake_iff ⟨.obj 5, .obj 6, .int 1, []⟩ aslW
theorem aslShow_wrong1 : ¬Law (AslShow) (fun a => aslName a) := refutedBy aslShow_iff (.obj 5) aslW
/-- The level is shown with repr(). -/
theorem aslShow_wrong2 : ¬Law (AslShow) (fun a => (do let b ← rd a "buffer"; let n ← rd b "level"; let t ← lift (repA n); return .str (cs "<SystemLog (level " ++ (t ++ cs ")>")))) := refutedBy aslShow_iff (.obj 5) aslW
/-- The level is looked for in self. -/
theorem aslShow_wrong3 : ¬Law (AslShow) (fun a => (do let n ← rd a "level"; let t ← lift (fmtA n); return .str (cs "<SystemLog (level " ++ (t ++ cs ")>")))) := refutedBy aslShow_iff (.obj 5) aslW
/-- The text is written in one piece. -/
theorem aslWrite_wrong1 : ¬Law (AslWrite aslKinds) (fun a => (do let _ ← fn "super().write" [a]; return .int 3)) := refutedBy aslWrite_iff (st "a\nb") aslW
/-- The ends of the lines are lost. -/
theorem aslWrite_wrong2 : ¬Law (AslWrite aslKinds) (fun a => (do let _ ← fn "super().write" [st "a"]; let _ ← fn "super().write" [st "b"]; return .int 3)) := refutedBy aslWrite_iff (st "a\nb") aslW
theorem aslWrite_wrong3 : ¬Law (AslWrite aslKinds) (fun a => (do let _ ← aslWrite aslKinds a; return .none)) := refutedBy aslWrite_iff (st "a\nb") aslW
/-- The answers of super().write() are added up. -/
theorem aslWrite_wrong4 : ¬Law (AslWrite aslKinds) (fun a => (do let _ ← aslWrite aslKinds a; return .int 2)) := refutedBy aslWrite_iff (st "a\nb") aslW
/-- A text of a subclass is refused. -/
theorem aslWrite_wrong5 : ¬Law (AslWrite aslKinds) (fun a => fail (typeX (cs "write() argument must be str, not Path"))) := refutedBy aslWrite_iff (.obj 7) aslW
theorem aslWrite_wrong6 : ¬Law (AslWrite aslKinds) (fun a => return .int 0) := refutedBy aslWrite_iff .none aslW
theorem aslWrite_wrong7 : ¬Law (AslWrite aslKinds) (fun a => fail (typeX (cs "write() argument must be str, not AnObject"))) := refutedBy aslWrite_iff (.obj 8) aslW
theorem aslStream_wrong1 : ¬Law (AslStream) (fun a => aslStream (a.1, a.2.2, a.2.1)) := refutedBy aslStream_iff (.obj 5, .obj 6, .int 1) aslW
theorem aslStream_wrong2 : ¬Law (AslStream) (fun a => ns "level" (aslStream a)) := refutedBy aslStream_iff (.obj 5, .obj 6, .int 1) aslW
theorem aslStream_wrong3 : ¬Law (AslStream) (fun a => ns "log_write" (aslStream a)) := refutedBy aslStream_iff (.obj 5, .obj 6, .int 1) aslW
theorem aslName_wrong1 : ¬Law (AslName) (fun a => aslShow a) := refutedBy aslName_iff (.obj 5) aslW
/-- The level is shown with str(). -/
theorem aslName_wrong2 : ¬Law (AslName) (fun a => (do let n ← rd a "level"; let t ← lift (fmtA n); return .str (cs "<LogStream (level " ++ (t ++ cs ")>")))) := refutedBy aslName_iff (.obj 5) aslW
theorem aslName_wrong3 : ¬Law (AslName) (fun a => (do let n ← rd a "level"; let t ← lift (repA n); return .str (cs "<SystemLog (level " ++ (t ++ cs ")>")))) := refutedBy aslName_iff (.obj 5) aslW
theorem aslCan_wrong1 : ¬Law (AslCan) (fun a => return .bool false) := refutedBy aslCan_iff (.obj 5) aslW
theorem aslCan_wrong2 : ¬Law (AslCan) (fun a => return .none) := refutedBy aslCan_iff (.obj 5) aslW
theorem aslCan_wrong3 : ¬Law (AslCan) (fun a => rd a "writable") := refutedBy aslCan_iff (.obj 5) aslW
/-- The length of what was written is given. -/
theorem aslPut_wrong1 : ¬Law (AslPut aslKinds) (fun a => (do let _ ← aslPut aslKinds a; return .int 3)) := refutedBy aslPut_iff (.obj 5, bytesV [65, 0]) aslW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
