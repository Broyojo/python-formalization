import PyLean.TextLibs.Asc.WrongAsc

/-! Lib/curses/ascii.py: wrong functions that the laws of Asc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ascDigit_wrong1 : ¬Law (AscDigit) (fun a => return .bool true) := refutedBy ascDigit_iff (.int 65) acW
theorem ascDigit_wrong2 : ¬Law (AscDigit) (fun a => ascRange a 48 56) := refutedBy ascDigit_iff (.int 57) acW
theorem ascDigit_wrong3 : ¬Law (AscDigit) (fun a => ascRange a 49 57) := refutedBy ascDigit_iff (.int 48) acW
theorem ascGraph_wrong1 : ¬Law (AscGraph) (fun a => ascPrint a) := refutedBy ascGraph_iff (.int 32) acW
theorem ascGraph_wrong2 : ¬Law (AscGraph) (fun a => return .bool false) := refutedBy ascGraph_iff (.int 65) acW
theorem ascGraph_wrong3 : ¬Law (AscGraph) (fun a => return .bool true) := refutedBy ascGraph_iff (.int 127) acW
theorem ascLower_wrong1 : ¬Law (AscLower) (fun a => ascUpper a) := refutedBy ascLower_iff (.int 65) acW
theorem ascLower_wrong2 : ¬Law (AscLower) (fun a => return .bool false) := refutedBy ascLower_iff (.int 122) acW
theorem ascLower_wrong3 : ¬Law (AscLower) (fun a => return .bool true) := refutedBy ascLower_iff (.int 123) acW
theorem ascPrint_wrong1 : ¬Law (AscPrint) (fun a => ascGraph a) := refutedBy ascPrint_iff (.int 32) acW
theorem ascPrint_wrong2 : ¬Law (AscPrint) (fun a => return .bool false) := refutedBy ascPrint_iff (.int 65) acW
theorem ascPrint_wrong3 : ¬Law (AscPrint) (fun a => return .bool true) := refutedBy ascPrint_iff (.int 127) acW
theorem ascPrint_wrong4 : ¬Law (AscPrint) (fun a => ascRange a 32 127) := refutedBy ascPrint_iff (.int 127) acW
theorem ascPunct_wrong1 : ¬Law (AscPunct) (fun a => ascGraph a) := refutedBy ascPunct_iff (.int 65) acW
theorem ascPunct_wrong2 : ¬Law (AscPunct) (fun a => return .bool true) := refutedBy ascPunct_iff (.int 32) acW
theorem ascPunct_wrong3 : ¬Law (AscPunct) (fun a => return .bool false) := refutedBy ascPunct_iff (.int 95) acW
theorem ascPunct_wrong4 : ¬Law (AscPunct) (fun a => ascPrint a) := refutedBy ascPunct_iff (.int 32) acW
theorem ascSpace_wrong1 : ¬Law (AscSpace) (fun a => ascBlank a) := refutedBy ascSpace_iff (.int 10) acW
theorem ascSpace_wrong2 : ¬Law (AscSpace) (fun a => ascAmong a (V.list [.int 9, .int 10, .int 13, .int 32])) := refutedBy ascSpace_iff (.int 11) acW
theorem ascSpace_wrong3 : ¬Law (AscSpace) (fun a => return .bool true) := refutedBy ascSpace_iff (.int 65) acW
theorem ascSpace_wrong4 : ¬Law (AscSpace) (fun a => return .bool true) := refutedBy ascSpace_iff (.int 160) acW
theorem ascUpper_wrong1 : ¬Law (AscUpper) (fun a => ascLower a) := refutedBy ascUpper_iff (.int 65) acW
theorem ascUpper_wrong2 : ¬Law (AscUpper) (fun a => return .bool false) := refutedBy ascUpper_iff (.int 90) acW
theorem ascUpper_wrong3 : ¬Law (AscUpper) (fun a => return .bool true) := refutedBy ascUpper_iff (.int 91) acW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
