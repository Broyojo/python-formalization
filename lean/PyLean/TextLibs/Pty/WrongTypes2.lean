import PyLean.TextLibs.Pty.WrongTypes

/-! Lib/pathlib/types.py: wrong functions that the laws of Pty/Types.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ptySuffix_wrong1 : ¬Law PtySuffix (fun a => ptyExt 0 a) := refutedBy ptySuffix_iff me1 ptyW
theorem ptySuffix_wrong2 : ¬Law PtySuffix (fun a => rd a "suffix") := refutedBy ptySuffix_iff me1 ptyW
theorem ptySuffix_wrong3 : ¬Law PtySuffix (fun a => argM "splitext" (fun _ => [st "/a/b.tar.gz"]) (ptySuffix a)) := refutedBy ptySuffix_iff me1 ptyW
theorem ptyStem_wrong1 : ¬Law PtyStem (fun a => ptyExt 1 a) := refutedBy ptyStem_iff me1 ptyW
theorem ptyStem_wrong2 : ¬Law PtyStem (fun a => rd a "stem") := refutedBy ptyStem_iff me1 ptyW
theorem ptyStem_wrong3 : ¬Law PtyStem (fun a => argM "splitext" (fun _ => [st "/a/b.tar.gz"]) (ptyStem a)) := refutedBy ptyStem_iff me1 ptyW
/-- The last one only -/
theorem ptySuffixes_wrong1 : ¬Law PtySuffixes (fun a => do let s ← ptyExt 1 a; lift (newOf [s])) := refutedBy ptySuffixes_iff me1 ptyW
/-- From the back -/
theorem ptySuffixes_wrong2 : ¬Law PtySuffixes (fun a => do let _ ← ptySuffixes a; lift (newOf [st ".gz", st ".tar"])) := refutedBy ptySuffixes_iff me1 ptyW
/-- A tuple -/
theorem ptySuffixes_wrong3 : ¬Law PtySuffixes (fun a => do let _ ← ptySuffixes a; return V.list [st ".tar", st ".gz"]) := refutedBy ptySuffixes_iff me1 ptyW
theorem ptyWithName_wrong1 : ¬Law PtyWithName (fun a => argM "with_segments" (fun _ => [st "c"]) (ptyWithName a)) := refutedBy ptyWithName_iff (me1, st "c") (ptyW [("split", [duo "" "c", duo "/a" "b.tar.gz"])])
theorem ptyWithName_wrong2 : ¬Law PtyWithName (fun a => argM "with_segments" (fun _ => [st "/a", st "c"]) (ptyWithName a)) := refutedBy ptyWithName_iff (me1, st "c") (ptyW [("split", [duo "" "c", duo "/a" "b.tar.gz"])])
/-- The name is not looked at. -/
theorem ptyWithName_wrong3 : ¬Law PtyWithName (fun a => me a.1 "with_segments" [st "/a/c"]) := refutedBy ptyWithName_iff (me1, st "c") (ptyW [("split", [duo "" "c", duo "/a" "b.tar.gz"])])
theorem ptyWithName_wrong4 : ¬Law PtyWithName (fun a => passL "ValueError" (ptyWithName a)) := refutedBy ptyWithName_iff (me1, st "c") ptyW
theorem ptyWithStem_wrong1 : ¬Law PtyWithStem (fun a => me a.1 "with_name" [a.2]) := refutedBy ptyWithStem_iff (me1, st "c") ptyW
theorem ptyWithStem_wrong2 : ¬Law PtyWithStem (fun a => argM "with_name" (fun _ => [st "c.tar.gz"]) (ptyWithStem a)) := refutedBy ptyWithStem_iff (me1, st "c") ptyW
theorem ptyWithStem_wrong3 : ¬Law PtyWithStem (fun a => passL "ValueError" (ptyWithStem a)) := refutedBy ptyWithStem_iff (me1, st "") ptyW
theorem ptyWithStem_wrong4 : ¬Law PtyWithStem (fun a => seeA "suffix" (.ok (st "")) (ptyWithStem a)) := refutedBy ptyWithStem_iff (me1, st "") ptyW
theorem ptyWithSuffix_wrong1 : ¬Law PtyWithSuffix (fun a => argM "with_name" (fun _ => [st "b.tar.gz.x"]) (ptyWithSuffix a)) := refutedBy ptyWithSuffix_iff (me1, st ".x") ptyW
/-- It has to begin with a dot. -/
theorem ptyWithSuffix_wrong2 : ¬Law PtyWithSuffix (fun a => passL "ValueError" (ptyWithSuffix a)) := refutedBy ptyWithSuffix_iff (me1, st "x") ptyW
theorem ptyWithSuffix_wrong3 : ¬Law PtyWithSuffix (fun a => passL "ValueError" (ptyWithSuffix a)) := refutedBy ptyWithSuffix_iff (me1, st ".x") (ptyW [] [("stem", .ok (st ""))])
theorem ptyWithSuffix_wrong4 : ¬Law PtyWithSuffix (fun a => ptyWithSuffix (a.1, st ".x")) := refutedBy ptyWithSuffix_iff (me1, st "") ptyW
theorem ptyWithSuffix_wrong5 : ¬Law PtyWithSuffix (fun a => passL "TypeError" (ptyWithSuffix a)) := refutedBy ptyWithSuffix_iff (me1, bz ".x") ptyW
theorem ptyPartsOf_wrong1 : ¬Law PtyPartsOf (fun a => return V.list [st "a", st "b.tar.gz"]) := refutedBy ptyPartsOf_iff me1 ptyW
theorem ptyPartsOf_wrong2 : ¬Law PtyPartsOf (fun a => return V.list [st "/", st "a", st "b.tar.gz"]) := refutedBy ptyPartsOf_iff me1 ptyW
theorem ptyPartsOf_wrong3 : ¬Law PtyPartsOf (fun a => do let r ← ptyAll a; return V.list (r.1 :: r.2)) := refutedBy ptyPartsOf_iff me1 ptyW
theorem ptyJoin_wrong1 : ¬Law PtyJoin (fun a => argM "with_segments" (·.take 2) (ptyJoin a)) := refutedBy ptyJoin_iff (me1, [st "x", st "y"]) ptyW
theorem ptyJoin_wrong2 : ¬Law PtyJoin (fun a => argM "with_segments" (·.drop 1) (ptyJoin a)) := refutedBy ptyJoin_iff (me1, [st "x", st "y"]) ptyW
theorem ptyJoin_wrong3 : ¬Law PtyJoin (fun a => argM "with_segments" (·.reverse) (ptyJoin a)) := refutedBy ptyJoin_iff (me1, [st "x", st "y"]) ptyW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
