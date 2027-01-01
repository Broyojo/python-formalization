import PyLean.TextLibs.Dbm.WrongLite

/-! Lib/dbm/sqlite3.py and Lib/dbm/__init__.py: wrong functions that the laws of Dbm/Sqlite.lean and Dbm/Which.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A file that is not there is not None. -/
theorem dmwWhich_wrong2 : ¬Law DmwWhich (fun a => return st "") := no_lawG dmwWhich_iff dwN 60 (st "/x") dwW dwS (by decide +kernel)
theorem dmwWhich_wrong3 : ¬Law DmwWhich (fun a => hear "io.open" (o 20) (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") dwW dwS (by decide +kernel)
theorem dmwWhich_wrong4 : ¬Law DmwWhich (fun a => return .none) := no_lawG dmwWhich_iff dwN 60 (st "/x") (dwW [("io.open", [o 20])]) dwS (by decide +kernel)
theorem dmwWhich_wrong5 : ¬Law DmwWhich (fun a => sk "close" (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") (dwW [("io.open", [o 20])]) dwS (by decide +kernel)
theorem dmwWhich_wrong6 : ¬Law DmwWhich (fun a => argF "io.open" (fun l => l.take 1 ++ [st "r"]) (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") dwW dwS (by decide +kernel)
theorem dmwWhich_wrong7 : ¬Law DmwWhich (fun a => hear "read" (.ok (bz "k")) (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") (dwW [("io.open", [oops "OSError", oops "OSError", o 20]), ("os.stat", [o 86])]) dwS (by decide +kernel)
theorem dmwWhich_wrong8 : ¬Law DmwWhich (fun a => hear "read" (.ok (bytesV [0xce, 0x9a, 0x57, 0x14])) (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") (dwW [("io.open", [oops "OSError", oops "OSError", o 20]), ("read", [.ok (bytesV [0xce, 0x9a, 0x57, 0x13])])]) dwS (by decide +kernel)
theorem dmwWhich_wrong9 : ¬Law DmwWhich (fun a => hear "read" (.ok (bz "SQLite format 3")) (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") (dwW [("io.open", [oops "OSError", oops "OSError", o 20]), ("read", [.ok (bytesV (cs "SQLite format 3" ++ [0]))])]) dwS (by decide +kernel)
theorem dmwWhich_wrong10 : ¬Law DmwWhich (fun a => dmwWhich a >>= fun v => return (if v = .none then st "dbm.dumb" else v)) := no_lawG dmwWhich_iff dwN 60 (st "/x") dwW dwS (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
