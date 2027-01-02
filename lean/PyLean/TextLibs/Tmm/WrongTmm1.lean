import PyLean.TextLibs.Tmm.WrongTmm

/-! Lib/timeit.py, main(): wrong functions that the laws of Tmm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The exit code 0 is given for None. -/
theorem tmmMain_wrong1 : ¬Law (TmmMainL) (fun a => (do let _ ← tmmMain a.1 a.2; return .int 0)) := refutedBy tmmMain_iff (none, none) tmmW
/-- sys.argv is not looked at. -/
theorem tmmMain_wrong2 : ¬Law (TmmMainL) (fun a => tmmMain (some (Ut.listV [])) a.2) := refutedBy tmmMain_iff (none, none) tmmW
/-- The theme does not hear of the colours. -/
theorem tmmMain_wrong3 : ¬Law (TmmMainL) (fun a => argK "_colorize.get_theme" (fun _ => []) (tmmMain a.1 a.2)) := refutedBy tmmMain_iff (none, none) tmmW
/-- An option that the parser refuses does no harm. -/
theorem tmmMain_wrong4 : ¬Law (TmmMainL) (fun a => passL "ValueError" (tmmMain a.1 a.2)) := refutedBy tmmMain_iff (none, none) (tmmW [("add_argument", [tmmBad])])
/-- The SystemExit of the parser goes on. -/
theorem tmmMain_wrong5 : ¬Law (TmmMainL) (fun a => (do let _ ← tmmMain a.1 a.2; fail (builtinX "SystemExit" ["BaseException"] (cs "x")))) := refutedBy tmmMain_iff (none, none) (tmmW [("parse_args", [oops "SystemExit" ["BaseException"]])])
/-- Its code is not given. -/
theorem tmmMain_wrong6 : ¬Law (TmmMainL) (fun a => (do let _ ← tmmMain a.1 a.2; return .int 1)) := refutedBy tmmMain_iff (none, none) (tmmW [("parse_args", [oops "SystemExit" ["BaseException"]])])
/-- The current directory is not put on the path. -/
theorem tmmRun_wrong1 : ¬Law (TmmRunL) (fun a => sk "insert" (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
theorem tmmRun_wrong2 : ¬Law (TmmRunL) (fun a => argM "insert" (fun _ => [.int 1, st "."]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
/-- Statement and setup are exchanged. -/
theorem tmmRun_wrong3 : ¬Law (TmmRunL) (fun a => argF "Timer" (fun l => [l.getD 1 .none, l.getD 0 .none, l.getD 2 .none]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
/-- No setup is the empty text. -/
theorem tmmRun_wrong4 : ¬Law (TmmRunL) (fun a => argF "Timer" (fun l => [l.getD 0 .none, st "", l.getD 2 .none]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
theorem tmmRun_wrong5 : ¬Law (TmmRunL) (fun a => argF "Timer" (fun l => l.take 2) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
theorem tmmRun_wrong6 : ¬Law (TmmRunL) (fun a => argM "repeat" (fun _ => [.int 2, .int 5]) (tmmRun a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) := refutedBy tmmRun_iff (.bool false, .obj 20, st "", .obj 32, .none) tmmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
