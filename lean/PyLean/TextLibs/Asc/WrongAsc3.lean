import PyLean.TextLibs.Asc.WrongAsc

/-! Lib/curses/ascii.py: wrong functions that the laws of Asc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ascXdigit_wrong1 : ¬Law (AscXdigit) (fun a => ascDigit a) := refutedBy ascXdigit_iff (.int 65) acW
theorem ascXdigit_wrong2 : ¬Law (AscXdigit) (fun a => ascAlnum a) := refutedBy ascXdigit_iff (.int 71) acW
theorem ascXdigit_wrong3 : ¬Law (AscXdigit) (fun a => return .bool false) := refutedBy ascXdigit_iff (.int 102) acW
theorem ascXdigit_wrong4 : ¬Law (AscXdigit) (fun a => (do let d ← ascDigit a; if ← lift (truthM d) then return d else ascRange a 65 70)) := refutedBy ascXdigit_iff (.int 97) acW
theorem ascCtrl_wrong1 : ¬Law (AscCtrl) (fun a => ascCntrl a) := refutedBy ascCtrl_iff (.int 127) acW
theorem ascCtrl_wrong2 : ¬Law (AscCtrl) (fun a => return .bool true) := refutedBy ascCtrl_iff (.int 32) acW
theorem ascCtrl_wrong3 : ¬Law (AscCtrl) (fun a => return .bool false) := refutedBy ascCtrl_iff (.int 0) acW
theorem ascMeta_wrong1 : ¬Law (AscMeta) (fun a => return .bool true) := refutedBy ascMeta_iff (.int 65) acW
theorem ascMeta_wrong2 : ¬Law (AscMeta) (fun a => return .bool true) := refutedBy ascMeta_iff (.int 127) acW
theorem ascMeta_wrong3 : ¬Law (AscMeta) (fun a => return .bool false) := refutedBy ascMeta_iff (.int 128) acW
theorem ascMeta_wrong4 : ¬Law (AscMeta) (fun a => (do let b ← ascAscii a; return .bool !(decide (b = .bool true)))) := refutedBy ascMeta_iff (.int (-1)) acW
theorem ascBits_wrong1 : ¬Law (AscBits "&" 127) (fun a => ascBits "&" 31 a) := refutedBy ascBits_iff (.int 65) acW
theorem ascBits_wrong2 : ¬Law (AscBits "&" 127) (fun a => ascBits "&" 255 a) := refutedBy ascBits_iff (.int 200) acW
theorem ascBits_wrong3 : ¬Law (AscBits "&" 127) (fun a => return a) := refutedBy ascBits_iff (.int 200) acW
/-- The number is given for a text. -/
theorem ascBits_wrong4 : ¬Law (AscBits "&" 127) (fun a => ascBits "&" 127 (.int 97)) := refutedBy ascBits_iff (st "a") acW
/-- Only the bit 0x80 is taken away. -/
theorem ascBits_wrong5 : ¬Law (AscBits "&" 31) (fun a => ascBits "&" 127 a) := refutedBy ascBits_iff (.int 65) acW
theorem ascBits_wrong6 : ¬Law (AscBits "&" 31) (fun a => ascBits "|" 31 a) := refutedBy ascBits_iff (.int 65) acW
theorem ascBits_wrong7 : ¬Law (AscBits "&" 31) (fun a => return .int 1) := refutedBy ascBits_iff (st "a") acW
theorem ascBits_wrong8 : ¬Law (AscBits "|" 128) (fun a => return a) := refutedBy ascBits_iff (.int 65) acW
theorem ascBits_wrong9 : ¬Law (AscBits "|" 128) (fun a => ascBits "&" 128 a) := refutedBy ascBits_iff (.int 65) acW
/-- The bit is added again. -/
theorem ascBits_wrong10 : ¬Law (AscBits "|" 128) (fun a => (do let n ← ascCode a; return .int ((numOf n).getD 0 + 128))) := refutedBy ascBits_iff (.int 200) acW
theorem ascUnctrl_wrong1 : ¬Law (AscUnctrl) (fun a => return st "^a") := refutedBy ascUnctrl_iff (.int 1) acW
theorem ascUnctrl_wrong2 : ¬Law (AscUnctrl) (fun a => return st "^") := refutedBy ascUnctrl_iff (.int 127) acW
/-- The bit 0x80 is not shown. -/
theorem ascUnctrl_wrong3 : ¬Law (AscUnctrl) (fun a => ascRep a) := refutedBy ascUnctrl_iff (.int 200) acW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
