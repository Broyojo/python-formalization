import PyLean.TextLibs.Txp.WrongTxp

/-! Lib/curses/textpad.py: wrong functions that the laws of Txp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The column may be behind the last one. -/
theorem txpEnd_wrong2 : ¬Law (TxpEnd) (fun a => (do let _ ← txpEnd a; return .int 9)) := refutedBy txpEnd_iff ((.obj 5, .int 1)) txpW
theorem txpEnd_wrong3 : ¬Law (TxpEnd) (fun a => sk "_update_max_yx" (txpEnd a)) := refutedBy txpEnd_iff ((.obj 5, .int 1)) txpW
theorem txpInsert_wrong1 : ¬Law (TxpInsert (.obj 5)) (fun a => sk "_update_max_yx" (txpInsert (.obj 5) a)) := refutedBy txpInsert_iff (.int 97) txpW
theorem txpInsert_wrong2 : ¬Law (TxpInsert (.obj 5)) (fun a => txpInsert (.obj 5) (.int 98)) := refutedBy txpInsert_iff (.int 97) txpW
/-- Nothing is put into the last corner. -/
theorem txpInsert_wrong3 : ¬Law (TxpInsert (.obj 5)) (fun a => sk "insch" (txpInsert (.obj 5) a)) := refutedBy txpInsert_iff (.int 97) (txpW [("getyx", [.ok (V.list [.int 3, .int 8])])])
/-- The attributes are lost there. -/
theorem txpInsert_wrong4 : ¬Law (TxpInsert (.obj 5)) (fun a => argM "insch" (·.take 1) (txpInsert (.obj 5) a)) := refutedBy txpInsert_iff (.int 97) (txpW [("getyx", [.ok (V.list [.int 3, .int 8])])])
/-- The cursor is not put back. -/
theorem txpInsert_wrong5 : ¬Law (TxpInsert (.obj 5)) (fun a => sk "move" (txpInsert (.obj 5) a)) := refutedBy txpInsert_iff (.int 97) (txpW [("_isprint", [.ok (.bool true), .ok (.bool false)])] [("insert_mode", .ok (.bool true))])
theorem txpCommand_wrong1 : ¬Law (TxpCommand (.obj 5)) (fun a => ns "lastcmd" (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 2) txpW
/-- ^b is the end. -/
theorem txpCommand_wrong2 : ¬Law (TxpCommand (.obj 5)) (fun a => (do let _ ← txpCommand (.obj 5) a; return .int 0)) := refutedBy txpCommand_iff (.int 2) txpW
/-- The cursor goes to the right. -/
theorem txpCommand_wrong3 : ¬Law (TxpCommand (.obj 5)) (fun a => argM "move" (fun _ => [.int 1, .int 3]) (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 2) txpW
theorem txpCommand_wrong4 : ¬Law (TxpCommand (.obj 5)) (fun a => argM "move" (fun _ => [.int 1, .int 9]) (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 5) txpW
/-- ^h deletes nothing. -/
theorem txpCommand_wrong5 : ¬Law (TxpCommand (.obj 5)) (fun a => sk "delch" (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 8) txpW
/-- ^g is not the end. -/
theorem txpCommand_wrong6 : ¬Law (TxpCommand (.obj 5)) (fun a => (do let _ ← txpCommand (.obj 5) a; return .int 1)) := refutedBy txpCommand_iff (.int 7) txpW
/-- ^j is not the end in a window of one line. -/
theorem txpCommand_wrong7 : ¬Law (TxpCommand (.obj 5)) (fun a => (do let _ ← txpCommand (.obj 5) a; return .int 1)) := refutedBy txpCommand_iff (.int 10) (txpW [] [("maxy", .ok (.int 0))])
theorem txpCommand_wrong8 : ¬Law (TxpCommand (.obj 5)) (fun a => sk "clrtoeol" (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 11) txpW
theorem txpCommand_wrong9 : ¬Law (TxpCommand (.obj 5)) (fun a => sk "insertln" (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 15) txpW
theorem txpCommand_wrong10 : ¬Law (TxpCommand (.obj 5)) (fun a => sk "_end_of_line" (txpCommand (.obj 5) a)) := refutedBy txpCommand_iff (.int 14) txpW
/-- An unknown key is the end. -/
theorem txpCommand_wrong11 : ¬Law (TxpCommand (.obj 5)) (fun a => (do let _ ← txpCommand (.obj 5) a; return .int 0)) := refutedBy txpCommand_iff (.int 300) txpW
theorem txpGather_wrong1 : ¬Law (TxpGather) (fun a => (do let _ ← txpGather a; return st "")) := refutedBy txpGather_iff (.obj 5) txpW
theorem txpGather_wrong2 : ¬Law (TxpGather) (fun a => sk "move" (txpGather a)) := refutedBy txpGather_iff (.obj 5) txpW
/-- Each time the first line is looked at. -/
theorem txpGather_wrong3 : ¬Law (TxpGather) (fun a => argM "_end_of_line" (fun _ => [.int 0]) (txpGather a)) := refutedBy txpGather_iff (.obj 5) txpW
theorem txpEdit_wrong1 : ¬Law (fun a => TxpEdit a none) (fun a => sk "refresh" (txpEdit a none)) := refutedBy txpEdit_iff (.obj 5) txpW
theorem txpEdit_wrong2 : ¬Law (fun a => TxpEdit a none) (fun a => (do let _ ← txpEdit a none; return .none)) := refutedBy txpEdit_iff (.obj 5) txpW
/-- A function that was not given is called. -/
theorem txpEdit_wrong3 : ¬Law (fun a => TxpEdit a none) (fun a => txpEdit a (some (.obj 6))) := refutedBy txpEdit_iff (.obj 5) (txpW [("", [.ok (.int 7)])])
/-- Only one key is read. -/
theorem txpEdit_wrong4 : ¬Law (fun a => TxpEdit a none) (fun a => (do let _ ← me a "do_command" [.int 97] []; me a "gather" [] [])) := refutedBy txpEdit_iff (.obj 5) txpW
/-- The lines and the columns are exchanged. -/
theorem txpTest_wrong1 : ¬Law (TxpTest) (fun a => argF "curses.newwin" (fun _ => [.int 9, .int 4, .int 15, .int 20]) (txpTest a)) := refutedBy txpTest_iff (.obj 9) txpW
theorem txpTest_wrong2 : ¬Law (TxpTest) (fun a => sk "rectangle" (txpTest a)) := refutedBy txpTest_iff (.obj 9) txpW
theorem txpTest_wrong3 : ¬Law (TxpTest) (fun a => (do let _ ← txpTest a; return .none)) := refutedBy txpTest_iff (.obj 9) txpW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
