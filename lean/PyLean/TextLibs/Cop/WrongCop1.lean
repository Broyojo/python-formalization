import PyLean.TextLibs.Cop.WrongCop

/-! Lib/codeop.py: wrong functions that the laws of Cop/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The flags are not used in the check. -/
theorem copMaybe_wrong1 : ¬Law (CopMaybe) (fun a => copMaybe { a with flags := .int 0 }) := refutedBy copMaybe_iff (⟨.obj 5, st "x = 1", st "f", st "single", .int 7⟩) copW
/-- Nothing is checked first. -/
theorem copMaybe_wrong2 : ¬Law (CopMaybe) (fun a => (do let r ← app a.compiler [a.source, a.file, a.symbol] [(cs "incomplete_input", .bool false)]; return r)) := refutedBy copMaybe_iff (⟨.obj 5, st "x = 1", st "f", st "single", .int 7⟩) copW
/-- All warnings are ignored. -/
theorem copMaybe_wrong3 : ¬Law (CopMaybe) (fun a => argF "warnings.simplefilter" (·.take 1) (copMaybe a)) := refutedBy copMaybe_iff (⟨.obj 5, st "x = 1", st "f", st "single", .int 7⟩) copW
theorem copMaybe_wrong4 : ¬Law (CopMaybe) (fun a => (do let _ ← copMaybe a; return .none)) := refutedBy copMaybe_iff (⟨.obj 5, st "x = 1", st "f", st "single", .int 7⟩) copW
/-- A text that is wrong is taken for one that is not complete. -/
theorem copMaybe_wrong5 : ¬Law (CopMaybe) (fun a => (do let c ← fn "warnings.catch_warnings" []; let _ ← withO (α := V) c (fun _ => (do let _ ← fn "warnings.simplefilter" [st "ignore", V.list [cls "SyntaxWarning", cls "DeprecationWarning"]]; let b ← copCheck a (cs "x = 1"); return V.bool b)); return V.none)) := refutedBy copMaybe_iff (⟨.obj 5, st "x = 1", st "f", st "single", .int 7⟩) (copW [("", [oops "SyntaxError", oops "SyntaxError", o 24])])
/-- A text that is not complete is an error. -/
theorem copMaybe_wrong6 : ¬Law (CopMaybe) (fun a => (do let r ← app a.compiler [a.source, a.file, a.symbol] [(cs "flags", a.flags)]; return r)) := refutedBy copMaybe_iff (⟨.obj 5, st "x = 1", st "f", st "single", .int 7⟩) (copW [("", [copBad, copBad])])
theorem copMaybe_wrong7 : ¬Law (CopMaybe) (fun a => copMaybe { a with source := st "# c" }) := refutedBy copMaybe_iff ⟨.obj 5, st "pass", st "f", st "eval", .int 7⟩ copW
/-- A comment is not compiled. -/
theorem copMaybe_wrong8 : ¬Law (CopMaybe) (fun a => return .none) := refutedBy copMaybe_iff ⟨.obj 5, st "# c", st "f", st "single", .int 7⟩ copW
/-- An empty text is an expression. -/
theorem copMaybe_wrong9 : ¬Law (CopMaybe) (fun a => copMaybe { a with source := st "pass" }) := refutedBy copMaybe_iff ⟨.obj 5, st " \n", st "f", st "eval", .int 7⟩ copW
theorem copPlain_wrong1 : ¬Law (CopPlain) (fun a => copPlain { a with more := some (.bool false) }) := refutedBy copPlain_iff (⟨st "x", st "f", st "exec", none, none⟩) copW
theorem copPlain_wrong2 : ¬Law (CopPlain) (fun a => copPlain { a with more := none }) := refutedBy copPlain_iff ⟨st "x", st "f", st "exec", some (.bool false), none⟩ copW
theorem copPlain_wrong3 : ¬Law (CopPlain) (fun a => copPlain { a with flags := none }) := refutedBy copPlain_iff ⟨st "x", st "f", st "exec", none, some (.int 1)⟩ copW
/-- Only one flag is set. -/
theorem copPlain_wrong4 : ¬Law (CopPlain) (fun a => (do let r ← fn "compile" [a.source, a.file, a.symbol, .int 512]; return r)) := refutedBy copPlain_iff (⟨st "x", st "f", st "exec", none, none⟩) copW
theorem copPlain_wrong5 : ¬Law (CopPlain) (fun a => copPlain { a with file := a.symbol, symbol := a.file }) := refutedBy copPlain_iff (⟨st "x", st "f", st "exec", none, none⟩) copW
theorem copCommand_wrong1 : ¬Law (CopCommand) (fun a => copCommand { a with file := some (st "<string>") }) := refutedBy copCommand_iff (⟨st "x", none, none, none⟩) copW
theorem copCommand_wrong2 : ¬Law (CopCommand) (fun a => copCommand { a with symbol := some (st "exec") }) := refutedBy copCommand_iff (⟨st "x", none, none, none⟩) copW
theorem copCommand_wrong3 : ¬Law (CopCommand) (fun a => copCommand { a with flags := some (.int 16896) }) := refutedBy copCommand_iff (⟨st "x", none, none, none⟩) copW
theorem copCommand_wrong4 : ¬Law (CopCommand) (fun a => copCommand { a with file := a.symbol, symbol := a.file }) := refutedBy copCommand_iff ⟨st "x", some (st "f"), some (st "eval"), none⟩ copW
theorem copInit_wrong1 : ¬Law (CopInit) (fun a => (do let _ ← sets a "flags" (.int 512); return .none)) := refutedBy copInit_iff (.obj 5) copW
theorem copInit_wrong2 : ¬Law (CopInit) (fun a => (do let _ ← sets a "flags" (.int 0); return .none)) := refutedBy copInit_iff (.obj 5) copW
theorem copInit_wrong3 : ¬Law (CopInit) (fun a => return .none) := refutedBy copInit_iff (.obj 5) copW
/-- A feature is not remembered. -/
theorem copCall_wrong1 : ¬Law (CopCall) (fun a => sk "setattr" (copCall a)) := refutedBy copCall_iff (⟨.obj 5, st "x", st "f", st "exec", none, []⟩) copW
/-- The future statements of codeop itself are inherited. -/
theorem copCall_wrong2 : ¬Law (CopCall) (fun a => argF "compile" (·.take 4) (copCall a)) := refutedBy copCall_iff (⟨.obj 5, st "x", st "f", st "exec", none, []⟩) copW
/-- The features of before are not in force. -/
theorem copCall_wrong3 : ¬Law (CopCall) (fun a => argF "compile" (fun l => [l.getD 0 .none, l.getD 1 .none, l.getD 2 .none, .int 0, l.getD 4 .none]) (copCall a)) := refutedBy copCall_iff (⟨.obj 5, st "x", st "f", st "exec", none, []⟩) copW
/-- incomplete_input is not looked at. -/
theorem copCall_wrong4 : ¬Law (CopCall) (fun a => copCall { a with kw := [] }) := refutedBy copCall_iff ⟨.obj 5, st "x", st "f", st "exec", none, [(cs "incomplete_input", .bool false)]⟩ copW
/-- A 0 counts as False. -/
theorem copCall_wrong5 : ¬Law (CopCall) (fun a => copCall { a with kw := [(cs "incomplete_input", .bool false)] }) := refutedBy copCall_iff ⟨.obj 5, st "x", st "f", st "exec", none, [(cs "incomplete_input", .int 0)]⟩ copW
theorem copCall_wrong6 : ¬Law (CopCall) (fun a => copCall { a with flags := none }) := refutedBy copCall_iff ⟨.obj 5, st "x", st "f", st "exec", some (.int 1024), []⟩ copW
theorem copCall_wrong7 : ¬Law (CopCall) (fun a => (do let _ ← copCall a; return .none)) := refutedBy copCall_iff (⟨.obj 5, st "x", st "f", st "exec", none, []⟩) copW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
