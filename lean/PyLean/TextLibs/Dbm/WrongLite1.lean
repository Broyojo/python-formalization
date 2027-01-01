import PyLean.TextLibs.Dbm.WrongLite

/-! Lib/dbm/sqlite3.py and Lib/dbm/__init__.py: wrong functions that the laws of Dbm/Sqlite.lean and Dbm/Which.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The slashes stay. -/
theorem dmsUri_wrong1 : ¬Law DmsUri (fun a => do let p ← fn "Path" [a]; let p ← me p "absolute"; me p "as_uri") := refutedBy dmsUri_iff (st "/a//b") dlW
/-- One turn -/
theorem dmsUri_wrong2 : ¬Law DmsUri (fun a => do let p ← fn "Path" [a]; let p ← me p "absolute"; let _ ← me p "as_uri"; return st "file://a/b") := refutedBy dmsUri_iff (st "/a//b") dlW
theorem dmsUri_wrong3 : ¬Law DmsUri (fun a => sk "absolute" (dmsUri a)) := refutedBy dmsUri_iff (st "/a//b") dlW
theorem dmsUri_wrong4 : ¬Law DmsUri (fun a => return a) := refutedBy dmsUri_iff (st "/a//b") dlW
theorem dmsMake_wrong1 : ¬Law DmsMake (fun a => dmsMake { a with flag := st "w" }) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong2 : ¬Law DmsMake (fun a => sk "touch" (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong3 : ¬Law DmsMake (fun a => nk "touch" (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
/-- A file that is there is refused. -/
theorem dmsMake_wrong4 : ¬Law DmsMake (fun a => argK "touch" (·.take 1) (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong5 : ¬Law DmsMake (fun a => sk "unlink" (dmsMake a)) := refutedBy dmsMake_iff (dlA "n") dlW
theorem dmsMake_wrong6 : ¬Law DmsMake (fun a => dmsMake { a with flag := st "c" }) := refutedBy dmsMake_iff (dlA "n") dlW
theorem dmsMake_wrong7 : ¬Law DmsMake (fun a => argF "sqlite3.connect" (fun _ => [st "file:/x?mode=ro"]) (dmsMake a)) := refutedBy dmsMake_iff (dlA "r") dlW
theorem dmsMake_wrong8 : ¬Law DmsMake (fun a => nk "sqlite3.connect" (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong9 : ¬Law DmsMake (fun a => argM "_execute" (fun _ => [st "CREATE TABLE Dict (key, value)"]) (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong10 : ¬Law DmsMake (fun a => sk "_execute" (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong11 : ¬Law DmsMake (fun a => ns "_cx" (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") dlW
theorem dmsMake_wrong12 : ¬Law DmsMake (fun a => passL "error" (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") (dlW [("sqlite3.connect", [sqE "OperationalError"])])
theorem dmsMake_wrong13 : ¬Law DmsMake (fun a => hear "hasattr" no (dmsMake a)) := refutedBy dmsMake_iff (dlA "c") (dlW [("hasattr", [yes])])
theorem dmsMake_wrong14 : ¬Law DmsMake (fun a => passL "ValueError" (dmsMake a)) := refutedBy dmsMake_iff (dlA "rw") dlW
theorem dmsExec_wrong1 : ¬Law DmsExec (fun a => dmsExec { a with args := a.args.take 1 }) := refutedBy dmsExec_iff dlX dlW
theorem dmsExec_wrong2 : ¬Law DmsExec (fun a => dmsExec { a with args := a.args ++ [.none] }) := refutedBy dmsExec_iff dlX dlW
/-- No closing() -/
theorem dmsExec_wrong3 : ¬Law DmsExec (fun a => do let c ← rd a.self "_cx"; me c "execute" a.args a.kw) := refutedBy dmsExec_iff dlX dlW
theorem dmsExec_wrong4 : ¬Law DmsExec (fun a => dmsExec { a with kw := [] }) := refutedBy dmsExec_iff ({ dlX with kw := [(cs "a", .int 1)] }) dlW
theorem dmsExec_wrong5 : ¬Law DmsExec (fun a => passL "OSError" (dmsExec a)) := refutedBy dmsExec_iff dlX (dlW [] [("_cx", nn)])
/-- The exception of sqlite3 comes out. -/
theorem dmsExec_wrong6 : ¬Law DmsExec (fun a => do let _ ← lift (truthM (← rd a.self "_cx")); let c ← rd a.self "_cx"; let r ← me c "execute" a.args a.kw; fn "closing" [r]) := refutedBy dmsExec_iff dlX (dlW [("execute", [sqE "OperationalError"])])
theorem dmsLen_wrong1 : ¬Law DmsLen (fun a => me a "_execute" [st dmsSize]) := refutedBy dmsLen_iff me1 dlW
theorem dmsLen_wrong2 : ¬Law DmsLen (fun a => argM "_execute" (fun _ => [st "SELECT COUNT (value) FROM Dict"]) (dmsLen a)) := refutedBy dmsLen_iff me1 dlW
theorem dmsLen_wrong3 : ¬Law DmsLen (fun a => sk "with end" (dmsLen a)) := refutedBy dmsLen_iff me1 dlW
theorem dmsLen_wrong4 : ¬Law DmsLen (fun a => hear "fetchone" (.ok (V.list [.int 4])) (dmsLen a)) := refutedBy dmsLen_iff me1 dlW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
