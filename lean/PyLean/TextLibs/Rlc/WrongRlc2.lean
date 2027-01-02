import PyLean.TextLibs.Rlc.WrongRlc

/-! Lib/rlcompleter.py: wrong functions that the laws of Rlc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- An exception of eval() goes on. -/
theorem rlcAttr_wrong5 : ¬Law (RlcAttr) (fun a => (do let _ ← rlcAttr a; fail (builtinX "NameError" [] (cs "x")))) := refutedBy rlcAttr_iff (⟨.obj 5, st "x.", id, kindName⟩) (rlcW [("eval", [oops "NameError" ["Exception"]])])
theorem rlcAttr_wrong6 : ¬Law (RlcAttr) (fun a => return .none) := refutedBy rlcAttr_iff ⟨.obj 5, st "x", id, kindName⟩ rlcW
/-- Another type is named. -/
theorem rlcAttr_wrong7 : ¬Law (RlcAttr) (fun a => fail (typeX (cs "expected string or bytes-like object, got 'object'"))) := refutedBy rlcAttr_iff (⟨.obj 5, .obj 6, id, fun _ => List.replicate 210 76⟩) rlcW
theorem rlcAttr_wrong8 : ¬Law (RlcAttr) (fun a => fail (typeX (cs "expected string or bytes-like object, got '" ++ (List.replicate 210 76 ++ cs "'")))) := refutedBy rlcAttr_iff (⟨.obj 5, .obj 6, id, fun _ => List.replicate 210 76⟩) rlcW
/-- The bases are left out. -/
theorem rlcMembers_wrong1 : ¬Law (RlcMembers) (fun a => fn "dir" [a]) := refutedBy rlcMembers_iff (.obj 60) (rlcW [("hasattr", [.ok (.bool true)])])
/-- Only what the bases have -/
theorem rlcMembers_wrong2 : ¬Law (RlcMembers) (fun a => (do let _ ← rlcMembers a; lift (newOf [st "q"]))) := refutedBy rlcMembers_iff (.obj 60) (rlcW [("hasattr", [.ok (.bool true)])])
theorem rlcMembers_wrong3 : ¬Law (RlcMembers) (fun a => sk "get_class_members" (rlcMembers a)) := refutedBy rlcMembers_iff (.obj 60) (rlcW [("hasattr", [.ok (.bool true)])])
/-- The bases come first. -/
theorem rlcMembers_wrong4 : ¬Law (RlcMembers) (fun a => (do let _ ← rlcMembers a; lift (newOf [st "q", st "b", st "_c", st "ab"]))) := refutedBy rlcMembers_iff (.obj 60) (rlcW [("hasattr", [.ok (.bool true)])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
