import PyLean.TextLibs.Pty.WrongTypes

/-! Lib/pathlib/types.py: wrong functions that the laws of Pty/Types.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Then ** is one part. -/
theorem ptyMatch_wrong1 : ¬Law PtyMatch (fun a => nk "_PathGlobber" (ptyMatch a)) := refutedBy ptyMatch_iff (me1, st "*.py") ptyW
theorem ptyMatch_wrong2 : ¬Law PtyMatch (fun a => nk "compile" (ptyMatch a)) := refutedBy ptyMatch_iff (me1, st "*.py") ptyW
theorem ptyMatch_wrong3 : ¬Law PtyMatch (fun a => hear "normcase" (.ok (st "aa")) (ptyMatch a)) := refutedBy ptyMatch_iff (me1, st "*.py") ptyW
theorem ptyMatch_wrong4 : ¬Law PtyMatch (fun a => do let _ ← ptyMatch a; return .bool true) := refutedBy ptyMatch_iff (me1, st "*.py") ptyW
theorem ptyMatch_wrong5 : ¬Law PtyMatch (fun a => argF "_PathGlobber" (·.take 1) (ptyMatch a)) := refutedBy ptyMatch_iff (me1, st "*.py") ptyW
theorem ptyReadB_wrong1 : ¬Law PtyReadB (fun a => argK "vfsopen" (fun _ => [(cs "mode", st "r")]) (ptyReadB a)) := refutedBy ptyReadB_iff me1 ptyW
theorem ptyReadB_wrong2 : ¬Law PtyReadB (fun a => sk "with end" (ptyReadB a)) := refutedBy ptyReadB_iff me1 ptyW
theorem ptyReadB_wrong3 : ¬Law PtyReadB (fun a => argM "read" (fun _ => [.int 1]) (ptyReadB a)) := refutedBy ptyReadB_iff me1 ptyW
theorem ptyReadB_wrong4 : ¬Law PtyReadB (fun a => andV .none (ptyReadB a)) := refutedBy ptyReadB_iff me1 ptyW
theorem ptyReadT_wrong1 : ¬Law PtyReadT (fun a => argK "vfsopen" (·.take 3) (ptyReadT a)) := refutedBy ptyReadT_iff ptT ptyW
theorem ptyReadT_wrong2 : ¬Law PtyReadT (fun a => sk "text_encoding" (ptyReadT a)) := refutedBy ptyReadT_iff ptT ptyW
theorem ptyReadT_wrong3 : ¬Law PtyReadT (fun a => ptyReadT { a with errors := some (st "strict") }) := refutedBy ptyReadT_iff ptT ptyW
theorem ptyReadT_wrong4 : ¬Law PtyReadT (fun a => ptyReadT { a with newline := some (st "") }) := refutedBy ptyReadT_iff ptT ptyW
theorem ptyReadT_wrong5 : ¬Law PtyReadT (fun a => ptyReadT { a with encoding := some (st "utf-8") }) := refutedBy ptyReadT_iff ptT ptyW
theorem ptyGlob_wrong1 : ¬Law PtyGlob (fun a => argM "joinpath" (fun _ => []) (ptyGlob a)) := refutedBy ptyGlob_iff ptG ptQ
theorem ptyGlob_wrong2 : ¬Law PtyGlob (fun a => argM "selector" (fun _ => [V.list [st "a", st "*.py"]]) (ptyGlob a)) := refutedBy ptyGlob_iff ptG ptQ
theorem ptyGlob_wrong3 : ¬Law PtyGlob (fun a => ptyGlob { a with links := some (.bool false) }) := refutedBy ptyGlob_iff ptG ptQ
theorem ptyGlob_wrong4 : ¬Law PtyGlob (fun a => passL "NotImplementedError" (ptyGlob a)) := refutedBy ptyGlob_iff ptG ptyW
theorem ptyGlob_wrong5 : ¬Law PtyGlob (fun a => passL "NotImplementedError" (ptyGlob a)) := refutedBy ptyGlob_iff ({ ptG with links := some (.bool false) }) ptQ
theorem ptyGlob_wrong6 : ¬Law PtyGlob (fun a => passL "ValueError" (ptyGlob a)) := refutedBy ptyGlob_iff ({ ptG with pattern := st "" }) (ptyW [("split", [duo "" ""])])
theorem ptyWalk_wrong1 : ¬Law PtyWalk (fun a => ptyWalk { a with top := some (.bool false) }) := refutedBy ptyWalk_iff ptL plW
theorem ptyWalk_wrong2 : ¬Law PtyWalk (fun a => ptyWalk { a with follow := some (.bool true) }) := refutedBy ptyWalk_iff ptL plW
/-- What the caller leaves in the list is not followed. -/
theorem ptyWalk_wrong3 : ¬Law PtyWalk (fun a => hear "yield" (.ok (V.list [])) (ptyWalk a)) := refutedBy ptyWalk_iff ptL plW
/-- Without the files -/
theorem ptyWalk_wrong4 : ¬Law PtyWalk (fun a => argF "yield" (·.take 2) (ptyWalk a)) := refutedBy ptyWalk_iff ptL plW
theorem ptyWalk_wrong5 : ¬Law PtyWalk (fun a => passL "KeyboardInterrupt" (ptyWalk a)) := refutedBy ptyWalk_iff ptL (plW [("iterdir", [oops "KeyboardInterrupt" ["BaseException"]])])
theorem ptyWalk_wrong6 : ¬Law PtyWalk (fun a => do let p ← me a.self "iterdir"; let q ← lift (srcM p); let _ ← ptyEach q; return V.none) := refutedBy ptyWalk_iff ptL plW
theorem ptyWalk_wrong7 : ¬Law PtyWalk (fun a => ptyWalk { a with onerr := none }) := refutedBy ptyWalk_iff ({ ptL with onerr := some (.obj 80) }) (plW [("iterdir", [ose])])
theorem ptyCopy_wrong1 : ¬Law PtyCopy (fun a => nk "_copy_from" (ptyCopy a)) := refutedBy ptyCopy_iff ptC ptyW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
