import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/dbm/dumb.py: wrong functions that the laws of Dbm/Dumb.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem dmbIter_wrong1 : ¬Law DmbIter (fun a => passL "OSError" (dmbIter a)) := refutedBy dmbIter_iff me1 dbC
theorem dmbIter_wrong2 : ¬Law DmbIter (fun a => sk "setattr" (dmbIter a)) := refutedBy dmbIter_iff me1 dbC
theorem dmbIter_wrong3 : ¬Law DmbIter (fun a => rd a "_index") := refutedBy dmbIter_iff me1 dumW
theorem dmbIter_wrong4 : ¬Law DmbIter (fun a => dmbKeys a) := refutedBy dmbIter_iff me1 dumW
theorem dmbLen_wrong1 : ¬Law DmbLen (fun a => passL "OSError" (dmbLen a)) := refutedBy dmbLen_iff me1 dbC
theorem dmbLen_wrong2 : ¬Law DmbLen (fun a => sk "setattr" (dmbLen a)) := refutedBy dmbLen_iff me1 dbC
theorem dmbLen_wrong3 : ¬Law DmbLen (fun a => return .int 0) := refutedBy dmbLen_iff me1 dbC
theorem dmbLen_wrong4 : ¬Law DmbLen (fun a => andV (.int 1) (dmbLen a)) := refutedBy dmbLen_iff me1 dumW
theorem dmbClose_wrong1 : ¬Law DmbClose (fun a => passL "OSError" (dmbClose a)) := refutedBy dmbClose_iff me1 (dumW [("_commit", [oops "OSError"])])
/-- The names stay. -/
theorem dmbClose_wrong2 : ¬Law DmbClose (fun a => me a "_commit") := refutedBy dmbClose_iff me1 (dumW [("_commit", [oops "OSError"])])
theorem dmbClose_wrong3 : ¬Law DmbClose (fun a => ns "_index" (dmbClose a)) := refutedBy dmbClose_iff me1 (dumW [("_commit", [oops "OSError"])])
theorem dmbClose_wrong4 : ¬Law DmbClose (fun a => ns "_bakfile" (dmbClose a)) := refutedBy dmbClose_iff me1 (dumW [("_commit", [oops "OSError"])])
theorem dmbClose_wrong5 : ¬Law DmbClose (fun a => sk "_commit" (dmbClose a)) := refutedBy dmbClose_iff me1 (dumW [("_commit", [oops "OSError"])])
theorem dmbChmod_wrong1 : ¬Law DmbChmod (fun a => seeA "_mode" (.ok (.int 438)) (dmbChmod a)) := refutedBy dmbChmod_iff (me1, bz "d") dumW
theorem dmbChmod_wrong2 : ¬Law DmbChmod (fun a => argM "chmod" (·.take 1) (dmbChmod a)) := refutedBy dmbChmod_iff (me1, bz "d") dumW
theorem dmbChmod_wrong3 : ¬Law DmbChmod (fun a => return .none) := refutedBy dmbChmod_iff (me1, bz "d") dumW
theorem dmbChmod_wrong4 : ¬Law DmbChmod (fun a => passL "OSError" (dmbChmod a)) := refutedBy dmbChmod_iff (me1, bz "d") (dumW [("chmod", [oops "OSError"])])
theorem dmbEnter_wrong1 : ¬Law DmbEnter (fun a => return .none) := refutedBy dmbEnter_iff me1 dumW
theorem dmbEnter_wrong2 : ¬Law DmbEnter (fun a => me a "_verify_open") := refutedBy dmbEnter_iff me1 dumW
theorem dmbEnter_wrong3 : ¬Law DmbEnter (fun a => andV a (me a "_verify_open")) := refutedBy dmbEnter_iff me1 dumW
theorem dmbExit_wrong1 : ¬Law DmbExit (fun a => return .none) := refutedBy dmbExit_iff (me1, [.none, .none, .none]) dumW
theorem dmbExit_wrong2 : ¬Law DmbExit (fun a => me a.1 "close" a.2) := refutedBy dmbExit_iff (me1, [.none, .none, .none]) dumW
/-- The exception of the block is swallowed. -/
theorem dmbExit_wrong3 : ¬Law DmbExit (fun a => andV a.1 (dmbExit a)) := refutedBy dmbExit_iff (me1, [.none, .none, .none]) dumW
theorem dmbExit_wrong4 : ¬Law DmbExit (fun a => me a.1 "_commit") := refutedBy dmbExit_iff (me1, [.none, .none, .none]) dumW
theorem dmbPlace_wrong1 : ¬Law DmbPlace (fun a => do let i ← rd a.1 "_index"; lift (itemGet i a.2)) := refutedBy dmbPlace_iff (me1, bz "a") dumW
theorem dmbPlace_wrong2 : ¬Law DmbPlace (fun a => hear "[]" (.ok (V.list [.int 3, .int 512])) (dmbPlace a)) := refutedBy dmbPlace_iff (me1, bz "a") dumW
theorem dmbPlace_wrong3 : ¬Law DmbPlace (fun a => return .int 512) := refutedBy dmbPlace_iff (me1, bz "a") dumW
theorem dmbPack_wrong1 : ¬Law DmbPack (fun a => sk "_commit" (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
