import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/dbm/dumb.py: wrong functions that the laws of Dbm/Dumb.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem dmbCommit_wrong8 : ¬Law DmbCommit (fun a => seeA "_modified" yes (dmbCommit a)) := refutedBy dmbCommit_iff me1 (dumW [] [("_modified", no)])
theorem dmbCommit_wrong9 : ¬Law DmbCommit (fun a => seeA "_index" (o 12) (dmbCommit a)) := refutedBy dmbCommit_iff me1 dbC
theorem dmbVerify_wrong1 : ¬Law DmbVerify (fun a => return .none) := refutedBy dmbVerify_iff me1 dbC
theorem dmbVerify_wrong2 : ¬Law DmbVerify (fun a => fail (dmbX "DBM object is closed")) := refutedBy dmbVerify_iff me1 dbC
theorem dmbVerify_wrong3 : ¬Law DmbVerify (fun a => fail (valueX (cs "DBM object has already been closed"))) := refutedBy dmbVerify_iff me1 dbC
theorem dmbVerify_wrong4 : ¬Law DmbVerify (fun a => do let _ ← dmbVerify a; fail (dmbX "DBM object has already been closed")) := refutedBy dmbVerify_iff me1 dumW
/-- Latin-1 -/
theorem dmbGet_wrong1 : ¬Law DmbGet (fun a => dmbGet (a.1, bz "é")) := refutedBy dmbGet_iff (me1, st "é") dumW
theorem dmbGet_wrong2 : ¬Law DmbGet (fun a => sk "_verify_open" (dmbGet a)) := refutedBy dmbGet_iff (me1, st "é") dumW
theorem dmbGet_wrong3 : ¬Law DmbGet (fun a => sk "seek" (dmbGet a)) := refutedBy dmbGet_iff (me1, st "é") dumW
theorem dmbGet_wrong4 : ¬Law DmbGet (fun a => argM "read" (fun _ => []) (dmbGet a)) := refutedBy dmbGet_iff (me1, st "é") dumW
theorem dmbGet_wrong5 : ¬Law DmbGet (fun a => argF "io.open" (fun l => l.take 1 ++ [st "r"]) (dmbGet a)) := refutedBy dmbGet_iff (me1, st "é") dumW
theorem dmbGet_wrong6 : ¬Law DmbGet (fun a => passL "KeyError" (dmbGet a)) := refutedBy dmbGet_iff (me1, st "é") (dumW [("[]", [oops "KeyError" ["LookupError"]])])
theorem dmbAppend_wrong1 : ¬Law DmbAppend (fun a => sk "seek" (dmbAppend a)) := refutedBy dmbAppend_iff (me1, bz "val") dumW
theorem dmbAppend_wrong2 : ¬Law DmbAppend (fun a => sk "write" (dmbAppend a)) := refutedBy dmbAppend_iff (me1, bz "val") dumW
theorem dmbAppend_wrong3 : ¬Law DmbAppend (fun a => hear "tell" (.ok (.int 512)) (dmbAppend a)) := refutedBy dmbAppend_iff (me1, bz "val") dumW
theorem dmbAppend_wrong4 : ¬Law DmbAppend (fun a => argM "seek" (fun _ => [.int 0]) (dmbAppend a)) := refutedBy dmbAppend_iff (me1, bz "val") dumW
theorem dmbAppend_wrong5 : ¬Law DmbAppend (fun a => argF "io.open" (fun l => l.take 1 ++ [st "wb"]) (dmbAppend a)) := refutedBy dmbAppend_iff (me1, bz "val") dumW
theorem dmbAppend_wrong6 : ¬Law DmbAppend (fun a => andV .none (dmbAppend a)) := refutedBy dmbAppend_iff (me1, bz "val") dumW
theorem dmbPut_wrong1 : ¬Law DmbPut (fun a => dmbPut (a.1, .int 0, a.2.2)) := refutedBy dmbPut_iff (me1, .int 512, bz "val") dumW
theorem dmbPut_wrong2 : ¬Law DmbPut (fun a => sk "seek" (dmbPut a)) := refutedBy dmbPut_iff (me1, .int 512, bz "val") dumW
theorem dmbPut_wrong3 : ¬Law DmbPut (fun a => sk "write" (dmbPut a)) := refutedBy dmbPut_iff (me1, .int 512, bz "val") dumW
theorem dmbPut_wrong4 : ¬Law DmbPut (fun a => argF "io.open" (fun l => l.take 1 ++ [st "wb"]) (dmbPut a)) := refutedBy dmbPut_iff (me1, .int 512, bz "val") dumW
theorem dmbPut_wrong5 : ¬Law DmbPut (fun a => dmbAppend (a.1, a.2.2)) := refutedBy dmbPut_iff (me1, .int 512, bz "val") dumW
theorem dmbAddKey_wrong1 : ¬Law DmbAddKey (fun a => sk "_chmod" (dmbAddKey a)) := refutedBy dmbAddKey_iff (me1, bz "k", V.list [.int 0, .int 4]) dumW
theorem dmbAddKey_wrong2 : ¬Law DmbAddKey (fun a => sk "[]=" (dmbAddKey a)) := refutedBy dmbAddKey_iff (me1, bz "k", V.list [.int 0, .int 4]) dumW
theorem dmbAddKey_wrong3 : ¬Law DmbAddKey (fun a => argF "io.open" (fun l => l.take 1 ++ [st "w"]) (dmbAddKey a)) := refutedBy dmbAddKey_iff (me1, bz "k", V.list [.int 0, .int 4]) dumW
theorem dmbAddKey_wrong4 : ¬Law DmbAddKey (fun a => nk "io.open" (dmbAddKey a)) := refutedBy dmbAddKey_iff (me1, bz "k", V.list [.int 0, .int 4]) dumW
/-- The bytes are not decoded. -/
theorem dmbAddKey_wrong5 : ¬Law DmbAddKey (fun a => argM "write" (fun _ => [st "b'k', (0, 4)\n"]) (dmbAddKey a)) := refutedBy dmbAddKey_iff (me1, bz "k", V.list [.int 0, .int 4]) dumW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
