import PyLean.TextLibs.Dbm.WrongLite

/-! Lib/dbm/sqlite3.py and Lib/dbm/__init__.py: wrong functions that the laws of Dbm/Sqlite.lean and Dbm/Which.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A TypeError of the length comes out. -/
theorem dmsKeys_wrong6 : ¬Law DmsKeys (fun a => do let k ← fn "MutableMapping.keys" [a]; let _ ← lift (srcM k); let _ ← lift (lenZ k); let l ← listL k; lift (newOf l)) := refutedBy dmsKeys_iff me1 (dlW [("MutableMapping.keys", [o 71]), ("len", [oops "TypeError"])])
theorem dmsKeys_wrong7 : ¬Law DmsKeys (fun a => passL "ValueError" (dmsKeys a)) := refutedBy dmsKeys_iff me1 (dlW [("MutableMapping.keys", [o 71]), ("len", [oops "ValueError"])])
theorem dmsEnter_wrong1 : ¬Law DmsEnter (fun a => return .none) := refutedBy dmsEnter_iff me1 dlW
theorem dmsEnter_wrong2 : ¬Law DmsEnter (fun a => rd a "_cx") := refutedBy dmsEnter_iff me1 dlW
theorem dmsEnter_wrong3 : ¬Law DmsEnter (fun a => andV a (me a "_execute" [st "BEGIN"])) := refutedBy dmsEnter_iff me1 dlW
theorem dmsExit_wrong1 : ¬Law DmsExit (fun a => return .none) := refutedBy dmsExit_iff (me1, [.none, .none, .none]) dlW
theorem dmsExit_wrong2 : ¬Law DmsExit (fun a => me a.1 "close" a.2) := refutedBy dmsExit_iff (me1, [.none, .none, .none]) dlW
theorem dmsExit_wrong3 : ¬Law DmsExit (fun a => me a.1 "commit") := refutedBy dmsExit_iff (me1, [.none, .none, .none]) dlW
theorem dmsExit_wrong4 : ¬Law DmsExit (fun a => andV a.1 (dmsExit a)) := refutedBy dmsExit_iff (me1, [.none, .none, .none]) dlW
theorem dmsPack_wrong1 : ¬Law DmsPack (fun a => return .none) := refutedBy dmsPack_iff me1 dlW
theorem dmsPack_wrong2 : ¬Law DmsPack (fun a => argM "_execute" (fun _ => [st "REINDEX"]) (dmsPack a)) := refutedBy dmsPack_iff me1 dlW
theorem dmsPack_wrong3 : ¬Law DmsPack (fun a => me a "_execute" [st "VACUUM"]) := refutedBy dmsPack_iff me1 dlW
theorem dmsOpen_wrong1 : ¬Law DmsOpen (fun a => dmsOpen (a.1, some (st "c"), a.2.2)) := refutedBy dmsOpen_iff (st "/x", none, none) dlW
theorem dmsOpen_wrong2 : ¬Law DmsOpen (fun a => dmsOpen (a.1, a.2.1, some (.int 420))) := refutedBy dmsOpen_iff (st "/x", none, none) dlW
theorem dmsOpen_wrong3 : ¬Law DmsOpen (fun a => nk "_Database" (dmsOpen a)) := refutedBy dmsOpen_iff (st "/x", none, none) dlW
theorem dmsOpen_wrong4 : ¬Law DmsOpen (fun a => argF "_Database" (fun _ => []) (dmsOpen a)) := refutedBy dmsOpen_iff (st "/x", none, none) dlW
theorem dmwOpen_wrong1 : ¬Law DmwOpen (fun a => dmwOpen { a with flag := some (st "c") }) := no_lawG dmwOpen_iff dwN 60 dwO (dwW [("whichdb", [nn])]) dwS (by decide +kernel)
theorem dmwOpen_wrong2 : ¬Law DmwOpen (fun a => dmwOpen { a with mode := some (.int 420) }) := no_lawG dmwOpen_iff dwN 60 dwO dwW dwS (by decide +kernel)
theorem dmwOpen_wrong3 : ¬Law DmwOpen (fun a => sk "whichdb" (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO dwW dwS (by decide +kernel)
theorem dmwOpen_wrong4 : ¬Law DmwOpen (fun a => argM "open" (·.take 2) (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO dwW dwS (by decide +kernel)
theorem dmwOpen_wrong5 : ¬Law DmwOpen (fun a => hear "whichdb" nn (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 ({ dwO with flag := some (st "c") }) dwW dwS (by decide +kernel)
theorem dmwOpen_wrong6 : ¬Law DmwOpen (fun a => passL "error" (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO (dwW [("whichdb", [nn])]) dwS (by decide +kernel)
theorem dmwOpen_wrong7 : ¬Law DmwOpen (fun a => passL "error" (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO (dwW [("whichdb", [.ok (st "")])]) dwS (by decide +kernel)
theorem dmwOpen_wrong8 : ¬Law DmwOpen (fun a => passL "error" (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO (dwW [("in", [no])]) dwS (by decide +kernel)
theorem dmwOpen_wrong9 : ¬Law DmwOpen (fun a => passL "ImportError" (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO (dwW [("__import__", [oops "ImportError"])]) (dwS .none) (by decide +kernel)
theorem dmwOpen_wrong10 : ¬Law DmwOpen (fun a => sk "[]=" (dmwOpen a)) := no_lawG dmwOpen_iff dwN 60 dwO dwW (dwS .none) (by decide +kernel)
/-- An old file is opened. -/
theorem dmwOpen_wrong11 : ¬Law DmwOpen (fun a => dmwOpen { a with flag := some (st "r") }) := no_lawG dmwOpen_iff dwN 60 ({ dwO with flag := some (st "n") }) dwW dwS (by decide +kernel)
theorem dmwWhich_wrong1 : ¬Law DmwWhich (fun a => hear "os.fsencode" (.ok (bz "x")) (dmwWhich a)) := no_lawG dmwWhich_iff dwN 60 (st "/x") dwW dwS (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
