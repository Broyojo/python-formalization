import PyLean.TextLibs.Asc.WrongAsc

/-! Lib/curses/ascii.py: wrong functions that the laws of Asc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ascCode_wrong1 : ¬Law (AscCode) (fun a => return a) := refutedBy ascCode_iff (st "a") acW
theorem ascCode_wrong2 : ¬Law (AscCode) (fun a => return .int 97) := refutedBy ascCode_iff (st "b") acW
theorem ascCode_wrong3 : ¬Law (AscCode) (fun a => return .int 97) := refutedBy ascCode_iff (st "ab") acW
theorem ascCode_wrong4 : ¬Law (AscCode) (fun a => return .int 0) := refutedBy ascCode_iff (.int 5) acW
theorem ascAlnum_wrong1 : ¬Law (AscAlnum) (fun a => return .bool false) := refutedBy ascAlnum_iff (.int 65) acW
theorem ascAlnum_wrong2 : ¬Law (AscAlnum) (fun a => ascAlpha a) := refutedBy ascAlnum_iff (.int 48) acW
theorem ascAlnum_wrong3 : ¬Law (AscAlnum) (fun a => ascDigit a) := refutedBy ascAlnum_iff (.int 65) acW
theorem ascAlnum_wrong4 : ¬Law (AscAlnum) (fun a => return .bool true) := refutedBy ascAlnum_iff (.int 95) acW
theorem ascAlpha_wrong1 : ¬Law (AscAlpha) (fun a => ascUpper a) := refutedBy ascAlpha_iff (.int 97) acW
theorem ascAlpha_wrong2 : ¬Law (AscAlpha) (fun a => ascLower a) := refutedBy ascAlpha_iff (.int 65) acW
theorem ascAlpha_wrong3 : ¬Law (AscAlpha) (fun a => return .bool true) := refutedBy ascAlpha_iff (.int 91) acW
/-- The signs between the letters -/
theorem ascAlpha_wrong4 : ¬Law (AscAlpha) (fun a => ascRange a 65 122) := refutedBy ascAlpha_iff (.int 95) acW
theorem ascAscii_wrong1 : ¬Law (AscAscii) (fun a => return .bool true) := refutedBy ascAscii_iff (.int 128) acW
theorem ascAscii_wrong2 : ¬Law (AscAscii) (fun a => return .bool true) := refutedBy ascAscii_iff (.int (-1)) acW
theorem ascAscii_wrong3 : ¬Law (AscAscii) (fun a => ascRange a 0 126) := refutedBy ascAscii_iff (.int 127) acW
theorem ascAscii_wrong4 : ¬Law (AscAscii) (fun a => (do let x ← ascCode a; return .bool (decide ((numOf x).getD 0 ≤ 127)))) := refutedBy ascAscii_iff .none acW
theorem ascBlank_wrong1 : ¬Law (AscBlank) (fun a => ascSpace a) := refutedBy ascBlank_iff (.int 10) acW
theorem ascBlank_wrong2 : ¬Law (AscBlank) (fun a => return .bool true) := refutedBy ascBlank_iff (.int 65) acW
theorem ascBlank_wrong3 : ¬Law (AscBlank) (fun a => ascAmong a (V.list [.int 32])) := refutedBy ascBlank_iff (.int 9) acW
theorem ascBlank_wrong4 : ¬Law (AscBlank) (fun a => return .bool false) := refutedBy ascBlank_iff (.int 32) acW
theorem ascCntrl_wrong1 : ¬Law (AscCntrl) (fun a => ascRange a 0 31) := refutedBy ascCntrl_iff (.int 127) acW
theorem ascCntrl_wrong2 : ¬Law (AscCntrl) (fun a => return .bool true) := refutedBy ascCntrl_iff (.int 32) acW
theorem ascCntrl_wrong3 : ¬Law (AscCntrl) (fun a => ascDel a) := refutedBy ascCntrl_iff (.int 0) acW
theorem ascCntrl_wrong4 : ¬Law (AscCntrl) (fun a => ascCtrl a) := refutedBy ascCntrl_iff (.int 127) acW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
