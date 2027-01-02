import PyLean.TextLibs.Ptm.WrongPtm

/-! Lib/pty.py: wrong functions that the laws of Ptm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The terminal stays raw. -/
theorem ptmSpawn_wrong2 : ¬Law (PtmSpawn) (fun a => sk "tcsetattr" (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) ptmW
theorem ptmSpawn_wrong3 : ¬Law (PtmSpawn) (fun a => sk "close" (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) ptmW
theorem ptmSpawn_wrong4 : ¬Law (PtmSpawn) (fun a => sk "sys.audit" (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) ptmW
/-- The event has the text, and not the tuple. -/
theorem ptmSpawn_wrong5 : ¬Law (PtmSpawn) (fun a => argF "sys.audit" (fun _ => [st "pty.spawn", st "sh"]) (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) ptmW
/-- TCSANOW -/
theorem ptmSpawn_wrong6 : ¬Law (PtmSpawn) (fun a => argF "tcsetattr" (fun l => [.int 0, .int 0] ++ l.drop 2) (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) ptmW
/-- The name of the program is there once only. -/
theorem ptmSpawn_wrong7 : ¬Law (PtmSpawn) (fun a => argF "os.execlp" (·.drop 1) (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) (ptmW [("fork", [.ok (V.list [.int 0, .int 3])])])
/-- Without a terminal there is an error. -/
theorem ptmSpawn_wrong8 : ¬Law (PtmSpawn) (fun a => (do let _ ← ptmSpawn a; fail (builtinX "error" [] (cs "x")))) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) (ptmW [("tcgetattr", [oops "error"])])
/-- After an exception the terminal stays raw. -/
theorem ptmSpawn_wrong9 : ¬Law (PtmSpawn) (fun a => sk "tcsetattr" (ptmSpawn a)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) (ptmW [("_copy", [oops "ValueError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
