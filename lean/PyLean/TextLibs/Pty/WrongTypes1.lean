import PyLean.TextLibs.Pty.WrongTypes

/-! Lib/pathlib/types.py: wrong functions that the laws of Pty/Types.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ptyConst_wrong1 : ¬Law (PtyConst (some noIt)) (fun a => return .none) := refutedBy ptyConst_iff (me1, []) ptyW
theorem ptyConst_wrong2 : ¬Law (PtyConst (some noIt)) (fun a => fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "abstract"))) := refutedBy ptyConst_iff (me1, []) ptyW
theorem ptyConst_wrong3 : ¬Law (PtyConst (some noIt)) (fun a => fail (builtinX "TypeError" [] [])) := refutedBy ptyConst_iff (me1, []) ptyW
theorem ptyConst_wrong4 : ¬Law (PtyConst (some noIt)) (fun a => do let _ ← fn "vfspath" [a.1]; fail noIt) := refutedBy ptyConst_iff (me1, []) ptyW
theorem ptyConst_wrong5 : ¬Law (PtyConst none) (fun a => fail noIt) := refutedBy ptyConst_iff (me1, [st "a"]) ptyW
theorem ptyConst_wrong6 : ¬Law (PtyConst none) (fun a => return .bool false) := refutedBy ptyConst_iff (me1, [st "a"]) ptyW
theorem ptyConst_wrong7 : ¬Law (PtyConst none) (fun a => return a.1) := refutedBy ptyConst_iff (me1, [st "a"]) ptyW
theorem ptyConst_wrong8 : ¬Law (PtyConst none) (fun a => do let _ ← sets a.1 "sep" .none; return V.none) := refutedBy ptyConst_iff (me1, [st "a"]) ptyW
theorem ptyExplode_wrong1 : ¬Law PtyExplode (fun a => return V.list [a.1, .nil]) := refutedBy ptyExplode_iff (st "/a/b.tar.gz", .obj 9) (ptyW [("", [duo "/a" "b.tar.gz", duo "/" "a", duo "/" ""])])
/-- Not reversed -/
theorem ptyExplode_wrong2 : ¬Law PtyExplode (fun a => do let r ← ptyExplode a; return V.list [itV r 0, V.list [st "a", st "b.tar.gz"]]) := refutedBy ptyExplode_iff (st "/a/b.tar.gz", .obj 9) (ptyW [("", [duo "/a" "b.tar.gz", duo "/" "a", duo "/" ""])])
/-- One turn -/
theorem ptyExplode_wrong3 : ¬Law PtyExplode (fun a => do let r ← app a.2 [a.1]; return V.list [itV r 0, V.list [itV r 1]]) := refutedBy ptyExplode_iff (st "/a/b.tar.gz", .obj 9) (ptyW [("", [duo "/a" "b.tar.gz", duo "/" "a", duo "/" ""])])
theorem ptyExplode_wrong4 : ¬Law PtyExplode (fun a => do let r ← ptyExplode a; return V.list [st "", itV r 1]) := refutedBy ptyExplode_iff (st "/a/b.tar.gz", .obj 9) (ptyW [("", [duo "/a" "b.tar.gz", duo "/" "a", duo "/" ""])])
/-- A broken link is not there. -/
theorem ptyThere_wrong1 : ¬Law PtyThere (fun a => nk "exists" (ptyThere a)) := refutedBy ptyThere_iff me1 ptyW
theorem ptyThere_wrong2 : ¬Law PtyThere (fun a => do let i ← rd a "info"; me i "is_file") := refutedBy ptyThere_iff me1 ptyW
theorem ptyThere_wrong3 : ¬Law PtyThere (fun a => andV (.bool true) (ptyThere a)) := refutedBy ptyThere_iff me1 ptyW
theorem ptyScan_wrong1 : ¬Law PtyScan (fun a => argF "yield" (·.take 2) (ptyScan a)) := refutedBy ptyScan_iff me1 ptyW
theorem ptyScan_wrong2 : ¬Law PtyScan (fun a => argF "yield" (fun l => (l.take 2).reverse ++ l.drop 2) (ptyScan a)) := refutedBy ptyScan_iff me1 ptyW
theorem ptyScan_wrong3 : ¬Law PtyScan (fun a => do let l ← me a "iterdir"; let q ← lift (srcM l); ptyEach q) := refutedBy ptyScan_iff me1 (ptyW [("yield", [oops "StopIteration"])])
theorem ptyScan_wrong4 : ¬Law PtyScan (fun a => me a "iterdir") := refutedBy ptyScan_iff me1 ptyW
theorem ptyConcat_wrong1 : ¬Law PtyConcat (fun a => argM "with_segments" (fun _ => [st "x"]) (ptyConcat a)) := refutedBy ptyConcat_iff (me1, st "x") ptyW
theorem ptyConcat_wrong2 : ¬Law PtyConcat (fun a => argM "with_segments" (fun _ => [st "/a/b.tar.gz/x"]) (ptyConcat a)) := refutedBy ptyConcat_iff (me1, st "x") ptyW
theorem ptyConcat_wrong3 : ¬Law PtyConcat (fun a => argM "with_segments" (fun _ => [st "/a/b.tar.gz", st "x"]) (ptyConcat a)) := refutedBy ptyConcat_iff (me1, st "x") ptyW
theorem ptyAnchor_wrong1 : ¬Law PtyAnchor (fun a => return st "") := refutedBy ptyAnchor_iff me1 ptyW
theorem ptyAnchor_wrong2 : ¬Law PtyAnchor (fun a => return st "/") := refutedBy ptyAnchor_iff me1 ptyW
theorem ptyAnchor_wrong3 : ¬Law PtyAnchor (fun a => do let r ← ptyAll a; return V.list r.2) := refutedBy ptyAnchor_iff me1 ptyW
theorem ptyName_wrong1 : ¬Law PtyName (fun a => rd a "name") := refutedBy ptyName_iff me1 ptyW
theorem ptyName_wrong2 : ¬Law PtyName (fun a => hear "split" (duo "b.tar.gz" "/a") (ptyName a)) := refutedBy ptyName_iff me1 ptyW
theorem ptyName_wrong3 : ¬Law PtyName (fun a => do let r ← ptyAll a; return (r.2.getD 0 .none)) := refutedBy ptyName_iff me1 ptyW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
