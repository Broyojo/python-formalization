import PyLean.TextLibs.Pty.WrongTypes

/-! Lib/pathlib/types.py: wrong functions that the laws of Pty/Types.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ptyDiv_wrong1 : ¬Law PtyDiv (fun a => ptyRDiv a) := refutedBy ptyDiv_iff (me1, st "x") ptyW
theorem ptyDiv_wrong2 : ¬Law PtyDiv (fun a => argM "with_segments" (·.drop 1) (ptyDiv a)) := refutedBy ptyDiv_iff (me1, st "x") ptyW
theorem ptyDiv_wrong3 : ¬Law PtyDiv (fun a => passL "TypeError" (do let f ← rd a.1 "with_segments"; let p ← fn "vfspath" [a.1]; app f [p, a.2])) := refutedBy ptyDiv_iff (me1, st "x") (ptyW [("with_segments", [oops "TypeError"])])
theorem ptyDiv_wrong4 : ¬Law PtyDiv (fun a => passL "ValueError" (ptyDiv a)) := refutedBy ptyDiv_iff (me1, st "x") (ptyW [("with_segments", [oops "ValueError"])])
theorem ptyRDiv_wrong1 : ¬Law PtyRDiv (fun a => ptyDiv a) := refutedBy ptyRDiv_iff (me1, st "x") ptyW
theorem ptyRDiv_wrong2 : ¬Law PtyRDiv (fun a => argM "with_segments" (·.take 1) (ptyRDiv a)) := refutedBy ptyRDiv_iff (me1, st "x") ptyW
theorem ptyRDiv_wrong3 : ¬Law PtyRDiv (fun a => passL "TypeError" (do let f ← rd a.1 "with_segments"; let p ← fn "vfspath" [a.1]; app f [a.2, p])) := refutedBy ptyRDiv_iff (me1, st "x") (ptyW [("with_segments", [oops "TypeError"])])
theorem ptyParent_wrong1 : ¬Law PtyParent (fun a => return a) := refutedBy ptyParent_iff me1 ptyW
theorem ptyParent_wrong2 : ¬Law PtyParent (fun a => return st "/a") := refutedBy ptyParent_iff me1 ptyW
theorem ptyParent_wrong3 : ¬Law PtyParent (fun a => argM "with_segments" (fun _ => [st "/"]) (ptyParent a)) := refutedBy ptyParent_iff me1 ptyW
theorem ptyParent_wrong4 : ¬Law PtyParent (fun a => me a "with_segments" [st "/"]) := refutedBy ptyParent_iff me1 (ptyW [("vfspath", [.ok (st "/")]), ("split", [duo "/" ""])])
theorem ptyParents_wrong1 : ¬Law PtyParents (fun a => do let p ← ptyParent a; return V.list [p]) := refutedBy ptyParents_iff me1 ptyW
theorem ptyParents_wrong2 : ¬Law PtyParents (fun a => do let r ← ptyParents a; lift (newOf ((itemsU r).getD []))) := refutedBy ptyParents_iff me1 ptyW
theorem ptyParents_wrong3 : ¬Law PtyParents (fun a => do let r ← ptyParents a; return V.list ((itemsU r).getD []).reverse) := refutedBy ptyParents_iff me1 ptyW
theorem ptyRel_wrong1 : ¬Law PtyRel (fun a => ptyRel { a with up := none }) := refutedBy ptyRel_iff ptR ptyW
/-- No '..' -/
theorem ptyRel_wrong2 : ¬Law PtyRel (fun a => argM "with_segments" (·.drop 1) (ptyRel a)) := refutedBy ptyRel_iff ptR ptyW
theorem ptyRel_wrong3 : ¬Law PtyRel (fun a => argM "with_segments" (fun _ => [st "..", st "/", st "a", st "b"]) (ptyRel a)) := refutedBy ptyRel_iff ptR ptyW
theorem ptyRel_wrong4 : ¬Law PtyRel (fun a => passL "ValueError" (ptyRel a)) := refutedBy ptyRel_iff ({ ptR with up := none }) ptyW
theorem ptyRel_wrong5 : ¬Law PtyRel (fun a => passL "ValueError" (ptyRel a)) := refutedBy ptyRel_iff ptR (ptyW [] [("name", .ok (st ".."))])
theorem ptyRel_wrong6 : ¬Law PtyRel (fun a => passL "ValueError" (ptyRel a)) := refutedBy ptyRel_iff ptR (ptyW [("is_relative_to", [no])])
theorem ptyRel_wrong7 : ¬Law PtyRel (fun a => hear "is_relative_to" yes (ptyRel a)) := refutedBy ptyRel_iff ptR ptyW
theorem ptyRel_wrong8 : ¬Law PtyRel (fun a => passL "TypeError" (ptyRel a)) := refutedBy ptyRel_iff ptR (ptyW [] [("parents", o 71)])
/-- Another name in the text -/
theorem ptyRel_wrong9 : ¬Law PtyRel (fun a => ptyRel { a with kind := cs "object" }) := refutedBy ptyRel_iff ptR (ptyW [] [("parents", o 71)])
theorem ptyWithin_wrong1 : ¬Law PtyWithin (fun a => lift (eqZ a.2 a.1)) := refutedBy ptyWithin_iff (me1, .obj 69) (ptyW [] [("parents", o 72)])
theorem ptyWithin_wrong2 : ¬Law PtyWithin (fun a => do let p ← rd a.1 "parents"; let b ← lift (inM a.2 p); return .bool b) := refutedBy ptyWithin_iff (me1, .obj 69) (ptyW [] [("parents", o 72)])
theorem ptyWithin_wrong3 : ¬Law PtyWithin (fun a => hear "in" no (ptyWithin a)) := refutedBy ptyWithin_iff (me1, .obj 69) (ptyW [] [("parents", o 72)])
theorem ptyWithin_wrong4 : ¬Law PtyWithin (fun a => andV (.bool true) (ptyWithin a)) := refutedBy ptyWithin_iff (me1, .obj 69) (ptyW [("==", [o 73])])
theorem ptyWithin_wrong5 : ¬Law PtyWithin (fun a => do let _ ← ptyWithin a; return .bool false) := refutedBy ptyWithin_iff (me1, .obj 70) ptyW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
