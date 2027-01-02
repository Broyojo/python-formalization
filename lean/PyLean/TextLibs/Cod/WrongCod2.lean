import PyLean.TextLibs.Cod.WrongCod

/-! Lib/code.py: wrong functions that the laws of Cod/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The value as it was -/
theorem codShow_wrong5 : ¬Law (CodShow) (fun a => argM "_excepthook" (fun l => l.take 1 ++ [.obj 32, .obj 33]) (codShow a)) := refutedBy codShow_iff (cdS) cdW
/-- A SystemExit of sys.excepthook ends here. -/
theorem codShow_wrong6 : ¬Law (CodShow) (fun a => passL "SystemExit" (codShow a)) := refutedBy codShow_iff (cdS) (cdW [("excepthook", [oops "SystemExit"])] [("excepthook", .ok (mth "excepthook"))])
theorem codShow_wrong7 : ¬Law (CodShow) (fun a => sk "__excepthook__" (codShow a)) := refutedBy codShow_iff (cdS) cdHook
theorem codShow_wrong8 : ¬Law (CodShow) (fun a => argF "print" (fun _ => []) (codShow a)) := refutedBy codShow_iff (cdS) cdHook
/-- e keeps its __context__. -/
theorem codShow_wrong9 : ¬Law (CodShow) (fun a => argM "__excepthook__" (fun l => l.map fun v => match V.members v with | some [m, e, _, n] => if m = cls "exc.__traceback__" then V.list [m, e, cls "exc.__context__", n] else v | _ => v) (codShow a)) := refutedBy codShow_iff (cdS) cdHook2
/-- The traceback of e is shown with the frame of this method. -/
theorem codShow_wrong10 : ¬Law (CodShow) (fun a => argM "__excepthook__" (fun l => l.map fun v => match V.members v with | some [m, e, c, _] => if m = cls "exc.__traceback__" then V.list [m, e, c, .int 0] else v | _ => v) (codShow a)) := refutedBy codShow_iff (cdS) cdHook2
/-- A source of None counts as an empty one. -/
theorem codShow_wrong11 : ¬Law (CodShow) (fun a => codShow { a with source := if a.source = .none then st "" else a.source }) := refutedBy codShow_iff ({ cdS with source := .none }) cdW
/-- Bytes are split like a text: at a \x0b. -/
theorem codShow_wrong12 : ¬Law (CodShow) (fun a => codShow { a with source := match rawIn a.source with | some t => .str t | none => a.source }) := refutedBy codShow_iff ({ cdS with source := rawV "bytes" (cs "a\nb") }) cdW
/-- The first line only -/
theorem codFormat_wrong1 : ¬Law (CodFormat) (fun a => argM "write" (fun _ => [st "a"]) (codFormat a)) := refutedBy codFormat_iff (⟨me1, cls "E", .obj 32, .obj 33⟩) cdW
theorem codFormat_wrong2 : ¬Law (CodFormat) (fun a => argF "traceback.format_exception" (·.take 2) (codFormat a)) := refutedBy codFormat_iff (⟨me1, cls "E", .obj 32, .obj 33⟩) cdW
theorem codFormat_wrong3 : ¬Law (CodFormat) (fun a => andV (st "ab") (codFormat a)) := refutedBy codFormat_iff (⟨me1, cls "E", .obj 32, .obj 33⟩) cdW
theorem codWrite_wrong1 : ¬Law (CodWrite) (fun a => me a.1 "write" [a.2]) := refutedBy codWrite_iff (me1, st "x") cdW
theorem codWrite_wrong2 : ¬Law (CodWrite) (fun a => sk "write" (codWrite a)) := refutedBy codWrite_iff (me1, st "x") cdW
theorem codWrite_wrong3 : ¬Law (CodWrite) (fun a => andV (.int 1) (codWrite a)) := refutedBy codWrite_iff (me1, st "x") cdW
theorem codMake_wrong1 : ¬Law (CodMake) (fun a => codMake { a with exit := some (.bool true) }) := refutedBy codMake_iff (⟨me1, none, none, none⟩) cdW
theorem codMake_wrong2 : ¬Law (CodMake) (fun a => codMake { a with file := some (st "<input>") }) := refutedBy codMake_iff (⟨me1, none, none, none⟩) cdW
theorem codMake_wrong3 : ¬Law (CodMake) (fun a => sk "resetbuffer" (codMake a)) := refutedBy codMake_iff (⟨me1, none, none, none⟩) cdW
theorem codMake_wrong4 : ¬Law (CodMake) (fun a => codMake { a with space := none }) := refutedBy codMake_iff ⟨me1, some (.obj 5), none, none⟩ cdW
theorem codReset_wrong1 : ¬Law (CodReset) (fun a => ns "buffer" (codReset a)) := refutedBy codReset_iff me1 cdW
theorem codReset_wrong2 : ¬Law (CodReset) (fun a => setTo "buffer" .none (codReset a)) := refutedBy codReset_iff me1 cdW
/-- A list that is always the same one -/
theorem codReset_wrong3 : ¬Law (CodReset) (fun a => setTo "buffer" (V.list []) (codReset a)) := refutedBy codReset_iff me1 cdW
/-- exit() is left as it was. -/
theorem codTalk_wrong1 : ¬Law (CodTalk) (fun a => ns "exit" (codTalk a)) := refutedBy codTalk_iff (⟨me1, none, none⟩) cdW
/-- No banner -/
theorem codTalk_wrong2 : ¬Law (CodTalk) (fun a => codTalk { a with banner := some (st "") }) := refutedBy codTalk_iff (⟨me1, none, none⟩) cdW
/-- No word at the end -/
theorem codTalk_wrong3 : ¬Law (CodTalk) (fun a => codTalk { a with bye := some (st "") }) := refutedBy codTalk_iff (⟨me1, none, none⟩) cdW
/-- sys.ps1 stays. -/
theorem codTalk_wrong4 : ¬Law (CodTalk) (fun a => sk "delattr" (codTalk a)) := refutedBy codTalk_iff (⟨me1, none, none⟩) (cdW [] [("ps1", oops "AttributeError")])
theorem codTalk_wrong5 : ¬Law (CodTalk) (fun a => ns "ps1" (codTalk a)) := refutedBy codTalk_iff (⟨me1, none, none⟩) (cdW [] [("ps1", oops "AttributeError")])
/-- Each exception ends it quietly. -/
theorem codTalk_wrong6 : ¬Law (CodTalk) (fun a => passL "ValueError" (codTalk a)) := refutedBy codTalk_iff (⟨me1, none, none⟩) (cdW [("raw_input", [oops "ValueError"])])
/-- The half of a command is kept behind a KeyboardInterrupt. -/
theorem codTalk_wrong7 : ¬Law (CodTalk) (fun a => sk "resetbuffer" (codTalk a)) := refutedBy codTalk_iff (⟨me1, none, none⟩) (cdW [("push", [oops "KeyboardInterrupt", no])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
