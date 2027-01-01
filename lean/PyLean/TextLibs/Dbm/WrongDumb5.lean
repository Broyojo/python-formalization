import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/dbm/dumb.py: wrong functions that the laws of Dbm/Dumb.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem dmbPack_wrong2 : ¬Law DmbPack (fun a => sk "truncate" (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
/-- In the order of the keys -/
theorem dmbPack_wrong3 : ¬Law DmbPack (fun a => nk "sorted" (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
theorem dmbPack_wrong4 : ¬Law DmbPack (fun a => ns "_modified" (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
theorem dmbPack_wrong5 : ¬Law DmbPack (fun a => sk "[]=" (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
theorem dmbPack_wrong6 : ¬Law DmbPack (fun a => argM "truncate" (fun _ => [.int 1024]) (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
theorem dmbPack_wrong7 : ¬Law DmbPack (fun a => sk "_verify_open" (dmbPack a)) := refutedBy dmbPack_iff me1 dumW
theorem dmbPack_wrong8 : ¬Law DmbPack (fun a => seeA "_readonly" no (dmbPack a)) := refutedBy dmbPack_iff me1 dbR
theorem dmbOpen_wrong1 : ¬Law DmbOpen (fun a => dmbOpen { a with flag := some (st "r") }) := refutedBy dmbOpen_iff dbO dumW
theorem dmbOpen_wrong2 : ¬Law DmbOpen (fun a => dmbOpen { a with mode := some (.int 420) }) := refutedBy dmbOpen_iff dbO (dumW [("os.umask", [.ok (.int 0)])])
/-- The mode is not cut. -/
theorem dmbOpen_wrong3 : ¬Law DmbOpen (fun a => hear "os.umask" (.ok (.int 0)) (dmbOpen a)) := refutedBy dmbOpen_iff dbO dumW
theorem dmbOpen_wrong4 : ¬Law DmbOpen (fun a => nk "_Database" (dmbOpen a)) := refutedBy dmbOpen_iff dbO dumW
theorem dmbOpen_wrong5 : ¬Law DmbOpen (fun a => passL "ValueError" (dmbOpen a)) := refutedBy dmbOpen_iff ({ dbO with flag := some (st "x") }) dumW
/-- An AttributeError goes on. -/
theorem dmbOpen_wrong6 : ¬Law DmbOpen (fun a => do let _ ← fn "os.umask" [.int 0]; dmbMade a.file (st "c") (.int 438)) := refutedBy dmbOpen_iff dbO (dumW [("os.umask", [oops "AttributeError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
