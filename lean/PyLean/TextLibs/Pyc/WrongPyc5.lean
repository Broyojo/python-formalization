import PyLean.TextLibs.Pyc.WrongPyc

/-! Lib/_pyrepl/commands.py: wrong functions that the laws of Pyc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pcHistory_wrong4 : ¬Law (PcHistory) (fun a => sk "invalidate_full" (pcHistory a)) := refutedBy pcHistory_iff (.obj 5) pycW
/-- A failure of the pager goes no further. -/
theorem pcHistory_wrong5 : ¬Law (PcHistory) (fun a => passL "ValueError" (pcHistory a)) := refutedBy pcHistory_iff (.obj 5) (pycW [] [("get_pager", [oops "ValueError" ["Exception"]])])
/-- It can only be turned off. -/
theorem pcPaste_wrong1 : ¬Law (PcPaste) (fun a => setTo "paste_mode" (.bool false) (pcPaste a)) := refutedBy pcPaste_iff (.obj 5) pycW
theorem pcPaste_wrong2 : ¬Law (PcPaste) (fun a => ns "paste_mode" (pcPaste a)) := refutedBy pcPaste_iff (.obj 5) pycW
theorem pcPaste_wrong3 : ¬Law (PcPaste) (fun a => sk "invalidate_prompt" (pcPaste a)) := refutedBy pcPaste_iff (.obj 5) pycW
theorem pcPaste_wrong4 : ¬Law (PcPaste) (fun a => setTo "paste_mode" (.bool true) (pcPaste a)) := refutedBy pcPaste_iff (.obj 5) (pycW [("paste_mode", yes)])
/-- What comes after the end is lost. -/
theorem pcBracketed_wrong1 : ¬Law (PcBracketed) (fun a => argM "insert" (fun _ => [st "ab"]) (pcBracketed a)) := refutedBy pcBracketed_iff (.obj 5) (pycW [("data", .ok (.str (cs "ab" ++ pcDone ++ cs "c")))])
/-- The end stays in the text. -/
theorem pcBracketed_wrong2 : ¬Law (PcBracketed) (fun a => argM "insert" (fun _ => [.str (cs "ab" ++ pcDone ++ cs "c")]) (pcBracketed a)) := refutedBy pcBracketed_iff (.obj 5) (pycW [("data", .ok (.str (cs "ab" ++ pcDone ++ cs "c")))])
/-- The length is that of what is put in. -/
theorem pcBracketed_wrong3 : ¬Law (PcBracketed) (fun a => argK "trace" (fun _ => [(cs "l", .int 3), (cs "s", .int 2)]) (pcBracketed a)) := refutedBy pcBracketed_iff (.obj 5) (pycW [("data", .ok (.str (cs "ab" ++ pcDone ++ cs "c")))])
theorem pcBracketed_wrong4 : ¬Law (PcBracketed) (fun a => sk "trace" (pcBracketed a)) := refutedBy pcBracketed_iff (.obj 5) (pycW [("data", .ok (.str (cs "ab" ++ pcDone ++ cs "c")))])
theorem pcBracketed_wrong5 : ¬Law (PcBracketed) (fun a => sk "insert" (pcBracketed a)) := refutedBy pcBracketed_iff (.obj 5) (pycW [("data", .ok (.str (cs "ab" ++ pcDone ++ cs "c")))])
theorem pcBracketed_wrong6 : ¬Law (PcBracketed) (fun a => argK "trace" (fun _ => [(cs "l", .int 9), (cs "s", .int 7)]) (pcBracketed a)) := refutedBy pcBracketed_iff (.obj 5) (pycW [("data", .ok (.str (cs "ab" ++ pcDone ++ cs "c")))])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
