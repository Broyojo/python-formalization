import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/dbm/dumb.py: wrong functions that the laws of Dbm/Dumb.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Another default -/
theorem dmbMake_wrong1 : ¬Law DmbMake (fun a => dmbMake { a with flag := some (st "r") }) := refutedBy dmbMake_iff dbA dumW
theorem dmbMake_wrong2 : ¬Law DmbMake (fun a => asA "_create" "_update" (dmbMake a)) := refutedBy dmbMake_iff dbA dumW
theorem dmbMake_wrong3 : ¬Law DmbMake (fun a => ns "_index" (dmbMake a)) := refutedBy dmbMake_iff dbA dumW
theorem dmbMake_wrong4 : ¬Law DmbMake (fun a => setTo "_readonly" (.bool true) (dmbMake a)) := refutedBy dmbMake_iff dbA dumW
theorem dmbMake_wrong5 : ¬Law DmbMake (fun a => argM "_update" (fun _ => [st "r"]) (dmbMake a)) := refutedBy dmbMake_iff dbA dumW
theorem dmbMake_wrong6 : ¬Law DmbMake (fun a => return .none) := refutedBy dmbMake_iff dbA dumW
theorem dmbCreate_wrong1 : ¬Law DmbCreate (fun a => dmbCreate (a.1, st "r")) := refutedBy dmbCreate_iff (me1, st "c") dbG1
theorem dmbCreate_wrong2 : ¬Law DmbCreate (fun a => sk "close" (dmbCreate a)) := refutedBy dmbCreate_iff (me1, st "c") dumW
theorem dmbCreate_wrong3 : ¬Law DmbCreate (fun a => sk "_chmod" (dmbCreate a)) := refutedBy dmbCreate_iff (me1, st "c") dbG1
theorem dmbCreate_wrong4 : ¬Law DmbCreate (fun a => argF "io.open" (fun l => l.take 1 ++ [st "a"]) (dmbCreate a)) := refutedBy dmbCreate_iff (me1, st "c") dbG1
theorem dmbCreate_wrong5 : ¬Law DmbCreate (fun a => nk "io.open" (dmbCreate a)) := refutedBy dmbCreate_iff (me1, st "c") dbG1
theorem dmbCreate_wrong6 : ¬Law DmbCreate (fun a => passL "OSError" (dmbCreate a)) := refutedBy dmbCreate_iff (me1, st "r") dbG1
theorem dmbCreate_wrong7 : ¬Law DmbCreate (fun a => sk "os.remove" (dmbCreate a)) := refutedBy dmbCreate_iff (me1, st "n") dumW
theorem dmbCreate_wrong8 : ¬Law DmbCreate (fun a => dmbTouch a.1 a.2) := refutedBy dmbCreate_iff (me1, st "n") dumW
theorem dmbUpdate_wrong1 : ¬Law DmbUpdate (fun a => ns "_modified" (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "c") (dumW [("next", [.ok (st "'k', (0, 4)\n"), oops "StopIteration"])])
theorem dmbUpdate_wrong2 : ¬Law DmbUpdate (fun a => ns "_index" (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "c") (dumW [("next", [.ok (st "'k', (0, 4)\n"), oops "StopIteration"])])
/-- The line end stays. -/
theorem dmbUpdate_wrong3 : ¬Law DmbUpdate (fun a => argF "ast.literal_eval" (fun _ => [st "'k', (0, 4)\n"]) (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "c") (dumW [("next", [.ok (st "'k', (0, 4)\n"), oops "StopIteration"])])
theorem dmbUpdate_wrong4 : ¬Law DmbUpdate (fun a => hear "ast.literal_eval" (.ok (V.list [st "é", V.list [.int 0, .int 4]])) (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "c") (dumW [("next", [.ok (st "'k', (0, 4)\n"), oops "StopIteration"])])
theorem dmbUpdate_wrong5 : ¬Law DmbUpdate (fun a => nk "io.open" (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "c") (dumW [("next", [.ok (st "'k', (0, 4)\n"), oops "StopIteration"])])
theorem dmbUpdate_wrong6 : ¬Law DmbUpdate (fun a => passL "OSError" (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "r") dbG1
theorem dmbUpdate_wrong7 : ¬Law DmbUpdate (fun a => sk "_chmod" (dmbUpdate a)) := refutedBy dmbUpdate_iff (me1, st "c") dbG1
theorem dmbCommit_wrong1 : ¬Law DmbCommit (fun a => return .none) := refutedBy dmbCommit_iff me1 dumW
theorem dmbCommit_wrong2 : ¬Law DmbCommit (fun a => sk "unlink" (dmbCommit a)) := refutedBy dmbCommit_iff me1 dumW
theorem dmbCommit_wrong3 : ¬Law DmbCommit (fun a => sk "rename" (dmbCommit a)) := refutedBy dmbCommit_iff me1 dumW
theorem dmbCommit_wrong4 : ¬Law DmbCommit (fun a => argM "rename" (fun l => l.reverse) (dmbCommit a)) := refutedBy dmbCommit_iff me1 dumW
theorem dmbCommit_wrong5 : ¬Law DmbCommit (fun a => sk "_chmod" (dmbCommit a)) := refutedBy dmbCommit_iff me1 dumW
theorem dmbCommit_wrong6 : ¬Law DmbCommit (fun a => ns "_modified" (dmbCommit a)) := refutedBy dmbCommit_iff me1 dumW
/-- A line without its end -/
theorem dmbCommit_wrong7 : ¬Law DmbCommit (fun a => argM "write" (fun _ => [st "'a', (0, 1)"]) (dmbCommit a)) := refutedBy dmbCommit_iff me1 dumW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
