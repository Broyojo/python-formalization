import PyLean.TextLibs.Dbm.WrongLite

/-! Lib/dbm/sqlite3.py and Lib/dbm/__init__.py: wrong functions that the laws of Dbm/Sqlite.lean and Dbm/Which.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem dmsGet_wrong1 : ¬Law DmsGet (fun a => argM "_execute" (·.take 1) (dmsGet a)) := refutedBy dmsGet_iff (me1, st "k") dlW
theorem dmsGet_wrong2 : ¬Law DmsGet (fun a => argM "_execute" (fun _ => [st dmsDrop, V.list [st "k"]]) (dmsGet a)) := refutedBy dmsGet_iff (me1, st "k") dlW
theorem dmsGet_wrong3 : ¬Law DmsGet (fun a => sk "with end" (dmsGet a)) := refutedBy dmsGet_iff (me1, st "k") dlW
theorem dmsGet_wrong4 : ¬Law DmsGet (fun a => passL "KeyError" (dmsGet a)) := refutedBy dmsGet_iff (me1, st "k") (dlW [("fetchone", [nn])])
theorem dmsGet_wrong5 : ¬Law DmsGet (fun a => dmsGet (a.1, bz "k")) := refutedBy dmsGet_iff (me1, st "k") dlW
theorem dmsSet_wrong1 : ¬Law DmsSet (fun a => dmsSet (a.1, a.2.2, a.2.1)) := refutedBy dmsSet_iff (me1, st "k", st "v") dlW
theorem dmsSet_wrong2 : ¬Law DmsSet (fun a => argM "_execute" (fun l => st "INSERT INTO Dict (key, value) VALUES (?, ?)" :: l.drop 1) (dmsSet a)) := refutedBy dmsSet_iff (me1, st "k", st "v") dlW
theorem dmsSet_wrong3 : ¬Law DmsSet (fun a => me a.1 "_execute" [st dmsStore, V.list [a.2.1, a.2.2]]) := refutedBy dmsSet_iff (me1, st "k", st "v") dlW
theorem dmsSet_wrong4 : ¬Law DmsSet (fun a => return .none) := refutedBy dmsSet_iff (me1, st "k", st "v") dlW
theorem dmsDel_wrong1 : ¬Law DmsDel (fun a => sk "_execute" (dmsDel a)) := refutedBy dmsDel_iff (me1, st "k") dlW
theorem dmsDel_wrong2 : ¬Law DmsDel (fun a => argM "_execute" (fun l => st "DELETE FROM Dict" :: l.drop 1) (dmsDel a)) := refutedBy dmsDel_iff (me1, st "k") dlW
theorem dmsDel_wrong3 : ¬Law DmsDel (fun a => sk "with end" (dmsDel a)) := refutedBy dmsDel_iff (me1, st "k") dlW
theorem dmsDel_wrong4 : ¬Law DmsDel (fun a => passL "KeyError" (dmsDel a)) := refutedBy dmsDel_iff (me1, st "k") (dlW [] [("rowcount", .ok (.int 0))])
theorem dmsDel_wrong5 : ¬Law DmsDel (fun a => hear "bool" yes (dmsDel a)) := refutedBy dmsDel_iff (me1, st "k") (dlW [("bool", [no])] [("rowcount", o 71)])
theorem dmsIter_wrong1 : ¬Law DmsIter (fun a => argM "_execute" (fun _ => [st "SELECT value FROM Dict"]) (dmsIter a)) := refutedBy dmsIter_iff me1 dlW
/-- The rows, and not their keys -/
theorem dmsIter_wrong2 : ¬Law DmsIter (fun a => argF "yield" (fun l => [V.list l]) (dmsIter a)) := refutedBy dmsIter_iff me1 dlW
theorem dmsIter_wrong3 : ¬Law DmsIter (fun a => sk "with end" (dmsIter a)) := refutedBy dmsIter_iff me1 dlW
theorem dmsIter_wrong4 : ¬Law DmsIter (fun a => dmsRows a) := refutedBy dmsIter_iff me1 (dlW [("yield", [oops "StopIteration"])])
theorem dmsIter_wrong5 : ¬Law DmsIter (fun a => passL "error" (dmsIter a)) := refutedBy dmsIter_iff me1 (dlW [("next", [sqE "OperationalError"])])
theorem dmsClose_wrong1 : ¬Law DmsClose (fun a => sk "close" (dmsClose a)) := refutedBy dmsClose_iff me1 dlW
theorem dmsClose_wrong2 : ¬Law DmsClose (fun a => ns "_cx" (dmsClose a)) := refutedBy dmsClose_iff me1 dlW
theorem dmsClose_wrong3 : ¬Law DmsClose (fun a => return .none) := refutedBy dmsClose_iff me1 dlW
/-- A second close() -/
theorem dmsClose_wrong4 : ¬Law DmsClose (fun a => do let c ← rd a "_cx"; let _ ← me c "close"; let _ ← sets a "_cx" .none; return V.none) := refutedBy dmsClose_iff me1 (dlW [] [("_cx", nn)])
theorem dmsKeys_wrong1 : ¬Law DmsKeys (fun a => fn "MutableMapping.keys" [a]) := refutedBy dmsKeys_iff me1 dlW
theorem dmsKeys_wrong2 : ¬Law DmsKeys (fun a => hear "MutableMapping.keys" (.ok (V.list [bz "a"])) (dmsKeys a)) := refutedBy dmsKeys_iff me1 dlW
theorem dmsKeys_wrong3 : ¬Law DmsKeys (fun a => me a "__iter__") := refutedBy dmsKeys_iff me1 dlW
/-- The view is not asked for its length. -/
theorem dmsKeys_wrong4 : ¬Law DmsKeys (fun a => do let k ← fn "MutableMapping.keys" [a]; let l ← listL k; lift (newOf l)) := refutedBy dmsKeys_iff me1 (dlW [("MutableMapping.keys", [o 71])])
/-- The length comes before the iterator. -/
theorem dmsKeys_wrong5 : ¬Law DmsKeys (fun a => do let k ← fn "MutableMapping.keys" [a]; let _ ← hintL k; let l ← listL k; lift (newOf l)) := refutedBy dmsKeys_iff me1 (dlW [("MutableMapping.keys", [o 71])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
