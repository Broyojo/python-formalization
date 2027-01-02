import PyLean.TextLibs.Txp.WrongTxp

/-! Lib/curses/textpad.py: wrong functions that the laws of Txp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A line more. -/
theorem txpFrame_wrong1 : ¬Law (TxpFrame) (fun a => txpFrame { a with lry := .int 6 }) := refutedBy txpFrame_iff (⟨.obj 9, .int 1, .int 2, .int 5, .int 8⟩) txpW
/-- The lines and the columns are exchanged. -/
theorem txpFrame_wrong2 : ¬Law (TxpFrame) (fun a => txpFrame { a with uly := a.ulx, ulx := a.uly, lry := a.lrx, lrx := a.lry }) := refutedBy txpFrame_iff (⟨.obj 9, .int 1, .int 2, .int 5, .int 8⟩) txpW
theorem txpFrame_wrong3 : ¬Law (TxpFrame) (fun a => sk "addch" (txpFrame a)) := refutedBy txpFrame_iff (⟨.obj 9, .int 1, .int 2, .int 5, .int 8⟩) txpW
/-- The lines are one cell too long. -/
theorem txpFrame_wrong4 : ¬Law (TxpFrame) (fun a => argM "hline" (fun l => l.take 3 ++ [.int 6]) (txpFrame a)) := refutedBy txpFrame_iff (⟨.obj 9, .int 1, .int 2, .int 5, .int 8⟩) txpW
theorem txpFrame_wrong5 : ¬Law (TxpFrame) (fun a => (do let _ ← txpFrame a; return a.win)) := refutedBy txpFrame_iff (⟨.obj 9, .int 1, .int 2, .int 5, .int 8⟩) txpW
/-- The default of insert_mode is True. -/
theorem txpInit_wrong1 : ¬Law (fun a => TxpInit a (.obj 9) none) (fun a => txpInit a (.obj 9) (some (.bool true))) := refutedBy txpInit_iff (.obj 5) txpW
theorem txpInit_wrong2 : ¬Law (fun a => TxpInit a (.obj 9) none) (fun a => ns "lastcmd" (txpInit a (.obj 9) none)) := refutedBy txpInit_iff (.obj 5) txpW
theorem txpInit_wrong3 : ¬Law (fun a => TxpInit a (.obj 9) none) (fun a => sk "keypad" (txpInit a (.obj 9) none)) := refutedBy txpInit_iff (.obj 5) txpW
theorem txpInit_wrong4 : ¬Law (fun a => TxpInit a (.obj 9) none) (fun a => sk "_update_max_yx" (txpInit a (.obj 9) none)) := refutedBy txpInit_iff (.obj 5) txpW
theorem txpMax_wrong1 : ¬Law (TxpMax) (fun a => ns "maxx" (txpMax a)) := refutedBy txpMax_iff (.obj 5) txpW
/-- The sizes are kept in the place of the last line and column. -/
theorem txpMax_wrong2 : ¬Law (TxpMax) (fun a => (do let q ← rd a "win"; let p ← me q "getmaxyx" [] []; let _ ← lift (unpackS 2 p); let _ ← sets a "maxy" (.int 4); let _ ← sets a "maxx" (.int 9); return .none)) := refutedBy txpMax_iff (.obj 5) txpW
theorem txpMax_wrong3 : ¬Law (TxpMax) (fun a => (do let _ ← txpMax a; return .int 3)) := refutedBy txpMax_iff (.obj 5) txpW
/-- The attributes are not taken out. -/
theorem txpDecode_wrong1 : ¬Law (TxpDecode (.obj 5)) (fun a => argF "bytes" (fun _ => [listV [a]]) (txpDecode (.obj 5) a)) := refutedBy txpDecode_iff (.int 2097249) txpW
theorem txpDecode_wrong2 : ¬Law (TxpDecode (.obj 5)) (fun a => (do let _ ← txpDecode (.obj 5) a; return .none)) := refutedBy txpDecode_iff (.int 2097249) txpW
/-- A byte that is no character is an error. -/
theorem txpDecode_wrong3 : ¬Law (TxpDecode (.obj 5)) (fun a => argM "decode" (·.take 1) (txpDecode (.obj 5) a)) := refutedBy txpDecode_iff (.int 2097249) txpW
theorem txpChar_wrong1 : ¬Law (fun a => TxpChar a [.int 1, .int 2]) (fun a => txpChar a []) := refutedBy txpChar_iff (.obj 5) txpW
theorem txpChar_wrong2 : ¬Law (fun a => TxpChar a [.int 1, .int 2]) (fun a => txpChar a [.int 2, .int 1]) := refutedBy txpChar_iff (.obj 5) txpW
theorem txpChar_wrong3 : ¬Law (fun a => TxpChar a [.int 1, .int 2]) (fun a => argM "decode" (·.take 1) (txpChar a [.int 1, .int 2])) := refutedBy txpChar_iff (.obj 5) txpW
theorem txpCell_wrong1 : ¬Law (fun a => TxpCell a [.int 1, .int 2]) (fun a => txpCell a []) := refutedBy txpCell_iff (.obj 5) txpW
/-- The attributes are lost. -/
theorem txpCell_wrong2 : ¬Law (fun a => TxpCell a [.int 1, .int 2]) (fun a => (do let _ ← txpCell a [.int 1, .int 2]; return .int 97)) := refutedBy txpCell_iff (.obj 5) txpW
/-- The character is lost. -/
theorem txpCell_wrong3 : ¬Law (fun a => TxpCell a [.int 1, .int 2]) (fun a => (do let _ ← txpCell a [.int 1, .int 2]; return .int 2097152)) := refutedBy txpCell_iff (.obj 5) txpW
theorem txpShown_wrong1 : ¬Law (TxpShown (.obj 5)) (fun a => (do let _ ← txpShown (.obj 5) a; return .bool false)) := refutedBy txpShown_iff (.int 97) txpW
theorem txpShown_wrong2 : ¬Law (TxpShown (.obj 5)) (fun a => me (.obj 5) "_decode" [a] []) := refutedBy txpShown_iff (.int 97) txpW
theorem txpShown_wrong3 : ¬Law (TxpShown (.obj 5)) (fun a => txpShown (.obj 5) (.int 98)) := refutedBy txpShown_iff (.int 97) txpW
/-- A key that is no character is decoded. -/
theorem txpKey_wrong1 : ¬Law (TxpKey (.obj 5)) (fun a => txpShown (.obj 5) a) := refutedBy txpKey_iff (.int 260) txpW
theorem txpKey_wrong2 : ¬Law (TxpKey (.obj 5)) (fun a => return .bool false) := refutedBy txpKey_iff (.int 97) txpW
theorem txpKey_wrong3 : ¬Law (TxpKey (.obj 5)) (fun a => (do let _ ← txpKey (.obj 5) a; return .bool true)) := refutedBy txpKey_iff (.int 260) txpW
/-- The place of the last character is given. -/
theorem txpEnd_wrong1 : ¬Law (TxpEnd) (fun a => (do let _ ← txpEnd a; return .int 7)) := refutedBy txpEnd_iff ((.obj 5, .int 1)) txpW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
