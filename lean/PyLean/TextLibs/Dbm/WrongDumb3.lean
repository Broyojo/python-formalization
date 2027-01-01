import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/dbm/dumb.py: wrong functions that the laws of Dbm/Dumb.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem dmbSet_wrong1 : ¬Law DmbSet (fun a => sk "_verify_open" (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") dumW
theorem dmbSet_wrong2 : ¬Law DmbSet (fun a => ns "_modified" (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") dumW
theorem dmbSet_wrong3 : ¬Law DmbSet (fun a => hear "in" no (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") dumW
theorem dmbSet_wrong4 : ¬Law DmbSet (fun a => sk "[]=" (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") dumW
theorem dmbSet_wrong5 : ¬Law DmbSet (fun a => argM "_setval" (fun l => l.take 1 ++ [st "val"]) (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") dumW
theorem dmbSet_wrong6 : ¬Law DmbSet (fun a => dmbSet (a.1, a.2.1, bytesV (List.replicate 513 0))) := refutedBy dmbSet_iff (me1, st "k", bytesV (List.replicate 512 0)) dumW
theorem dmbSet_wrong7 : ¬Law DmbSet (fun a => seeA "_readonly" no (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") dbR
theorem dmbSet_wrong8 : ¬Law DmbSet (fun a => dmbSet (a.1, a.2.1, bz "5")) := refutedBy dmbSet_iff (me1, st "k", .int 5) dumW
theorem dmbSet_wrong9 : ¬Law DmbSet (fun a => sk "_addkey" (dmbSet a)) := refutedBy dmbSet_iff (me1, st "k", st "val") (dumW [("in", [no])])
/-- The directory file keeps the key until close(). -/
theorem dmbDel_wrong1 : ¬Law DmbDel (fun a => sk "_commit" (dmbDel a)) := refutedBy dmbDel_iff (me1, st "k") dumW
theorem dmbDel_wrong2 : ¬Law DmbDel (fun a => ns "_modified" (dmbDel a)) := refutedBy dmbDel_iff (me1, st "k") dumW
theorem dmbDel_wrong3 : ¬Law DmbDel (fun a => sk "del []" (dmbDel a)) := refutedBy dmbDel_iff (me1, st "k") dumW
theorem dmbDel_wrong4 : ¬Law DmbDel (fun a => sk "_verify_open" (dmbDel a)) := refutedBy dmbDel_iff (me1, st "k") dumW
theorem dmbDel_wrong5 : ¬Law DmbDel (fun a => passL "KeyError" (dmbDel a)) := refutedBy dmbDel_iff (me1, st "k") (dumW [("del []", [oops "KeyError" ["LookupError"]])])
theorem dmbDel_wrong6 : ¬Law DmbDel (fun a => seeA "_readonly" no (dmbDel a)) := refutedBy dmbDel_iff (me1, st "k") dbR
theorem dmbKeys_wrong1 : ¬Law DmbKeys (fun a => passL "OSError" (dmbKeys a)) := refutedBy dmbKeys_iff me1 dbC
theorem dmbKeys_wrong2 : ¬Law DmbKeys (fun a => hear "setattr" ok (rd a "_index" >>= fun v => fail (typeX (cs "'NoneType' object is not iterable")))) := refutedBy dmbKeys_iff me1 dbC
/-- The TypeError stays in the traceback. -/
theorem dmbKeys_wrong3 : ¬Law DmbKeys (fun a => sk "setattr" (dmbKeys a)) := refutedBy dmbKeys_iff me1 dbC
theorem dmbKeys_wrong4 : ¬Law DmbKeys (fun a => rd a "_index") := refutedBy dmbKeys_iff me1 dumW
theorem dmbItems_wrong1 : ¬Law DmbItems (fun a => sk "_verify_open" (dmbItems a)) := refutedBy dmbItems_iff me1 dumW
theorem dmbItems_wrong2 : ¬Law DmbItems (fun a => hear "keys" (.ok (V.list [bz "a"])) (dmbItems a)) := refutedBy dmbItems_iff me1 dumW
theorem dmbItems_wrong3 : ¬Law DmbItems (fun a => hear "[]" (.ok (bz "v")) (dmbItems a)) := refutedBy dmbItems_iff me1 dumW
theorem dmbItems_wrong4 : ¬Law DmbItems (fun a => me a "keys") := refutedBy dmbItems_iff me1 dumW
theorem dmbHas_wrong1 : ¬Law DmbHas (fun a => passL "OSError" (dmbHas a)) := refutedBy dmbHas_iff (me1, st "k") dbC
theorem dmbHas_wrong2 : ¬Law DmbHas (fun a => return .bool false) := refutedBy dmbHas_iff (me1, st "k") dbC
theorem dmbHas_wrong3 : ¬Law DmbHas (fun a => sk "setattr" (dmbHas a)) := refutedBy dmbHas_iff (me1, st "k") dbC
theorem dmbHas_wrong4 : ¬Law DmbHas (fun a => dmbHas (a.1, bz "j")) := refutedBy dmbHas_iff (me1, st "k") dumW
theorem dmbHas_wrong5 : ¬Law DmbHas (fun a => andV (.bool false) (dmbHas a)) := refutedBy dmbHas_iff (me1, st "k") dumW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
