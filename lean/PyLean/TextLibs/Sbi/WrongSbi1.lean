import PyLean.TextLibs.Sbi.WrongSbi

/-! Lib/_sitebuiltins.py: wrong functions that the laws of Sbi/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem sbiMake_wrong1 : ¬Law (SbiMake) (fun a => sbiMake (a.1, a.2.2, a.2.1)) := refutedBy sbiMake_iff (.obj 5, st "quit", st "Ctrl-D") sbiW
/-- Nothing is set. -/
theorem sbiMake_wrong2 : ¬Law (SbiMake) (fun a => sk "setattr" (sbiMake a)) := refutedBy sbiMake_iff (.obj 5, st "quit", st "Ctrl-D") sbiW
/-- eof is lost. -/
theorem sbiMake_wrong3 : ¬Law (SbiMake) (fun a => (do let _ ← sets a.1 "name" a.2.1; return .none)) := refutedBy sbiMake_iff (.obj 5, st "quit", st "Ctrl-D") sbiW
/-- The key is always the same one. -/
theorem sbiRepr_wrong1 : ¬Law (SbiRepr) (fun a => return st "Use quit() or Ctrl-Z to exit") := refutedBy sbiRepr_iff (.obj 5) sbiW
theorem sbiRepr_wrong2 : ¬Law (SbiRepr) (fun a => (do let n ← rd a "name"; let t ← lift (strA n); return .str (cs "Use " ++ (t ++ (cs "() or " ++ (t ++ cs " to exit")))))) := refutedBy sbiRepr_iff (.obj 5) sbiW
/-- The text of Quitter in code.py -/
theorem sbiRepr_wrong3 : ¬Law (SbiRepr) (fun a => (do let n ← rd a "name"; let t ← lift (strA n); let e ← rd a "eof"; let e ← lift (strA e); return .str (cs "Use " ++ (t ++ (cs " or " ++ (e ++ cs " to exit")))))) := refutedBy sbiRepr_iff (.obj 5) sbiW
/-- The default code is 0. -/
theorem sbiExit_wrong1 : ¬Law (SbiExit) (fun a => sbiExit (a.1, some (.int 0))) := refutedBy sbiExit_iff (.obj 5, none) sbiW
/-- stdin is not closed. -/
theorem sbiExit_wrong2 : ¬Law (SbiExit) (fun a => sbiBye .none) := refutedBy sbiExit_iff (.obj 5, none) sbiW
/-- The code is lost. -/
theorem sbiExit_wrong3 : ¬Law (SbiExit) (fun a => sbiExit (a.1, none)) := refutedBy sbiExit_iff (.obj 5, some (.int 3)) sbiW
/-- An exception of close() goes on. -/
theorem sbiExit_wrong4 : ¬Law (SbiExit) (fun a => (do let i ← rd (cls "sys") "stdin"; let _ ← me i "close"; sbiBye .none)) := refutedBy sbiExit_iff (.obj 5, none) (sbiW [("close", [oops "KeyboardInterrupt"])])
theorem sbiPrinter_wrong1 : ¬Law (SbiPrinter) (fun a => sbiPrinter { a with files := a.dirs, dirs := a.files }) := refutedBy sbiPrinter_iff (⟨.obj 5, st "license", st "u", some (V.list [st "a", st "b"]), some (V.list [st "/x", st "/y"])⟩) sbiW
theorem sbiPrinter_wrong2 : ¬Law (SbiPrinter) (fun a => sbiPrinter { a with dirs := none }) := refutedBy sbiPrinter_iff (⟨.obj 5, st "license", st "u", some (V.list [st "a", st "b"]), some (V.list [st "/x", st "/y"])⟩) sbiW
theorem sbiPrinter_wrong3 : ¬Law (SbiPrinter) (fun a => sbiPrinter { a with name := a.data, data := a.name }) := refutedBy sbiPrinter_iff (⟨.obj 5, st "license", st "u", some (V.list [st "a", st "b"]), some (V.list [st "/x", st "/y"])⟩) sbiW
theorem sbiPrinter_wrong4 : ¬Law (SbiPrinter) (fun a => argF "os.path.join" List.reverse (sbiPrinter a)) := refutedBy sbiPrinter_iff (⟨.obj 5, st "license", st "u", some (V.list [st "a", st "b"]), some (V.list [st "/x", st "/y"])⟩) sbiW
/-- Without dirs the files of the current directory are taken. -/
theorem sbiPrinter_wrong5 : ¬Law (SbiPrinter) (fun a => sbiPrinter { a with dirs := some (V.list [st "."]) }) := refutedBy sbiPrinter_iff ⟨.obj 5, st "license", st "u", some (V.list [st "a"]), none⟩ sbiW
/-- Nothing is made. -/
theorem sbiSetup_wrong1 : ¬Law (SbiSetup) (fun a => (do let l ← rd a "_Printer__lines"; let _ ← lift (truthM l); return .none)) := refutedBy sbiSetup_iff (.obj 5) sbiW
/-- The encoding of the locale is used. -/
theorem sbiSetup_wrong2 : ¬Law (SbiSetup) (fun a => argK "open" (fun _ => []) (sbiSetup a)) := refutedBy sbiSetup_iff (.obj 5) sbiW
theorem sbiSetup_wrong3 : ¬Law (SbiSetup) (fun a => sk "setattr" (sbiSetup a)) := refutedBy sbiSetup_iff (.obj 5) sbiW
/-- The file is not closed. -/
theorem sbiSetup_wrong4 : ¬Law (SbiSetup) (fun a => sk "with end" (sbiSetup a)) := refutedBy sbiSetup_iff (.obj 5) sbiW
/-- A missing file is an error. -/
theorem sbiSetup_wrong5 : ¬Law (SbiSetup) (fun a => (do let _ ← rd a "_Printer__lines"; fail (builtinX "OSError" [] (cs "x")))) := refutedBy sbiSetup_iff (.obj 5) (sbiW [("open", [oops "OSError", o 23])])
/-- Each file is read, and the last one counts. -/
theorem sbiSetup_wrong6 : ¬Law (SbiSetup) (fun a => (do let l ← rd a "_Printer__lines"; let _ ← lift (truthM l); let v ← rd a "_Printer__filenames"; let _ ← listL v; let d ← sbiRead (st "/a") .none; let d ← sbiRead (st "/b") d.1; let l ← sbiLines d.1; let _ ← sets a "_Printer__lines" l; return .none)) := refutedBy sbiSetup_iff (.obj 5) sbiW
/-- The lines are not made first. -/
theorem sbiShow_wrong1 : ¬Law (SbiShow) (fun a => sk "_Printer__setup" (sbiShow a)) := refutedBy sbiShow_iff (.obj 5) sbiFull
/-- A long text is given in full. -/
theorem sbiShow_wrong2 : ¬Law (SbiShow) (fun a => (do let _ ← me a "_Printer__setup"; let t ← sbiText a; return .str t)) := refutedBy sbiShow_iff (.obj 5) (sbiW [] [("MAXLINES", .ok (.int 1)), ("_Printer__lines", .ok (listV [st "a", st "b"]))])
theorem sbiShow_wrong3 : ¬Law (SbiShow) (fun a => (do let _ ← sbiShow a; return st "Type license() to see the full text")) := refutedBy sbiShow_iff (.obj 5) (sbiW [] [("MAXLINES", .ok (.int 1)), ("_Printer__lines", .ok (listV [st "a", st "b"]))])
/-- The lines are put together without \n. -/
theorem sbiShow_wrong4 : ¬Law (SbiShow) (fun a => (do let _ ← sbiShow a; return st "ab")) := refutedBy sbiShow_iff (.obj 5) sbiFull
/-- The title is lost. -/
theorem sbiCall_wrong1 : ¬Law (SbiCall) (fun a => argK "" (fun _ => []) (sbiCall a)) := refutedBy sbiCall_iff (.obj 5) sbiFull
theorem sbiCall_wrong2 : ¬Law (SbiCall) (fun a => sk "_Printer__setup" (sbiCall a)) := refutedBy sbiCall_iff (.obj 5) sbiFull
/-- No pager is used. -/
theorem sbiCall_wrong3 : ¬Law (SbiCall) (fun a => (do let _ ← me a "_Printer__setup"; let t ← sbiText a; let _ ← rd a "_Printer__name"; let _ ← fn "print" [.str t]; return .none)) := refutedBy sbiCall_iff (.obj 5) sbiFull
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
