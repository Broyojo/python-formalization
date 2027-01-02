import PyLean.TextLibs.Pos.WrongPos

/-! Lib/pathlib/_os.py: wrong functions that the laws of Pos/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The paths are compared, not the files. -/
theorem posDifferent_wrong2 : ¬Law (PosDifferent) (fun a => (do let b ← posNe a.1 a.2; if b = true then return V.none else posSame "Source and target are the same file" a.1 a.2)) := refutedBy posDifferent_iff (.obj 5, .obj 6) posW
/-- Paths without info are never the same. -/
theorem posDifferent_wrong3 : ¬Law (PosDifferent) (fun a => (do let p ← posIds a.1 a.2; optL p (fun q => do let b ← posDiffer q.1 q.2; if b = true then return V.none else posSame "Source and target are the same file" a.1 a.2) (return V.none))) := refutedBy posDifferent_iff (.obj 5, .obj 6) (posW [] [("info", oops "AttributeError")])
/-- A file that is not there is an error. -/
theorem posDifferent_wrong4 : ¬Law (PosDifferent) (fun a => (do let p ← posIds a.1 a.2; optL p (fun q => do let x ← app q.1 []; let z ← app q.2 []; let b ← posNe x z; if b = true then return V.none else posSame "Source and target are the same file" a.1 a.2) (return V.none))) := refutedBy posDifferent_iff (.obj 5, .obj 6) (posW [("", [oops "OSError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
