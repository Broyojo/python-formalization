import PyLean.TextLibs.Lzb.WrongZstd

/-! Lib/compression/zstd/_zstdfile.py and __init__.py: wrong functions that the laws of Lzb/Zstd.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzsBounds_wrong3 : ¬Law (LzsBounds true) (fun a => argF "_zstd.get_param_bounds" (fun _ => [.obj 1]) (lzsBounds true a)) := refutedBy lzsBounds_iff me1 zfW
theorem lzsBounds_wrong4 : ¬Law (LzsBounds true) (fun a => return V.list [.int 1, .int 22]) := refutedBy lzsBounds_iff me1 zfW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
