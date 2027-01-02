import PyLean.TextLibs.Hsl.WrongHsl

/-! Lib/hashlib.py: wrong functions that the laws of Hsl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The file is taken for a BytesIO. -/
theorem hslFile_wrong6 : ¬Law (HslFile) (fun a => (do let o ← hslStart a.digest; let u ← rd o "update"; let x ← me a.file "getbuffer"; let _ ← app u [x]; return o)) := refutedBy hslFile_iff (⟨.obj 5, st "md5", none⟩) hslF
theorem hslFile_wrong7 : ¬Law (HslFile) (fun a => hslFile { a with digest := st "sha256" }) := refutedBy hslFile_iff ⟨.obj 5, .obj 6, none⟩ hslF
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
