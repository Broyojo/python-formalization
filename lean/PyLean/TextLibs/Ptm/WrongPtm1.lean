import PyLean.TextLibs.Ptm.WrongPtm

/-! Lib/pty.py: wrong functions that the laws of Ptm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Without os.openpty() there is no terminal. -/
theorem ptmOpen_wrong1 : ¬Law (PtmOpen) (fun a => fail (builtinX "AttributeError" [] (cs "x"))) := refutedBy ptmOpen_iff () ptmOldW
theorem ptmOpen_wrong2 : ¬Law (PtmOpen) (fun a => sk "import" (ptmOpen a)) := refutedBy ptmOpen_iff () ptmOldW
/-- The two descriptors are exchanged. -/
theorem ptmOpen_wrong3 : ¬Law (PtmOpen) (fun a => (do let _ ← ptmOpen a; return V.list [.int 4, .int 3])) := refutedBy ptmOpen_iff () ptmOldW
/-- The flags are lost. -/
theorem ptmOpen_wrong4 : ¬Law (PtmOpen) (fun a => argF "os.open" (·.take 1) (ptmOpen a)) := refutedBy ptmOpen_iff () ptmOldW
theorem ptmOpen_wrong5 : ¬Law (PtmOpen) (fun a => (do let _ ← fn "os.openpty"; return V.list [.int 4, .int 3])) := refutedBy ptmOpen_iff () ptmW
/-- An OSError of ioctl() goes on. -/
theorem ptmOpen_wrong6 : ¬Law (PtmOpen) (fun a => (do let _ ← ptmOpen a; fail (builtinX "OSError" [] (cs "x")))) := refutedBy ptmOpen_iff () (ptmOldW [("", [oops "OSError"])])
/-- The name of the other side is given. -/
theorem ptmFind_wrong1 : ¬Law (PtmFind) (fun a => (do let _ ← ptmFind a; return V.list [.int 4, st "/dev/ptyp0"])) := refutedBy ptmFind_iff () ptmW
theorem ptmFind_wrong2 : ¬Law (PtmFind) (fun a => (do let _ ← ptmFind a; return .int 4)) := refutedBy ptmFind_iff () ptmW
/-- The first OSError goes on. -/
theorem ptmFind_wrong3 : ¬Law (PtmFind) (fun a => (do let _ ← fn "os.open" [st "/dev/ptyp0", .int 2]; fail (builtinX "OSError" [] (cs "x")))) := refutedBy ptmFind_iff () (ptmW [("os.open", [oops "OSError", .ok (.int 4)])])
/-- The letter changes before the digit. -/
theorem ptmFind_wrong4 : ¬Law (PtmFind) (fun a => (do let _ ← fn "os.open" [st "/dev/ptyp0", .int 2]; let d ← fn "os.open" [st "/dev/ptyq0", .int 2]; return V.list [d, st "/dev/ttyq0"])) := refutedBy ptmFind_iff () (ptmW [("os.open", [oops "OSError", .ok (.int 4)])])
/-- The side of the child is given. -/
theorem ptmFork_wrong1 : ¬Law (PtmFork) (fun a => (do let _ ← ptmFork a; return V.list [.int 77, .int 4])) := refutedBy ptmFork_iff () ptmOldW
/-- The parent keeps the side of the child. -/
theorem ptmFork_wrong2 : ¬Law (PtmFork) (fun a => sk "os.close" (ptmFork a)) := refutedBy ptmFork_iff () ptmOldW
/-- The child gets no terminal. -/
theorem ptmFork_wrong3 : ¬Law (PtmFork) (fun a => sk "os.login_tty" (ptmFork a)) := refutedBy ptmFork_iff () (ptmOldW [("os.fork", [.ok (.int 0)])])
theorem ptmFork_wrong4 : ¬Law (PtmFork) (fun a => (do let _ ← ptmFork a; return V.list [.int 3, .int 77])) := refutedBy ptmFork_iff () ptmOldW
/-- The child leads no session. -/
theorem ptmFork_wrong5 : ¬Law (PtmFork) (fun a => sk "os.setsid" (ptmFork a)) := refutedBy ptmFork_iff () (ptmW [("os.forkpty", [.ok (V.list [.int 0, .int 3])])])
/-- An OSError of os.setsid() goes on. -/
theorem ptmFork_wrong6 : ¬Law (PtmFork) (fun a => (do let _ ← ptmFork a; fail (builtinX "OSError" [] (cs "x")))) := refutedBy ptmFork_iff () (ptmW [("os.forkpty", [.ok (V.list [.int 0, .int 3])]), ("os.setsid", [oops "OSError"])])
theorem ptmRead_wrong1 : ¬Law (PtmRead) (fun a => fn "os.read" [a, .int 4096]) := refutedBy ptmRead_iff (.int 3) ptmW
theorem ptmRead_wrong2 : ¬Law (PtmRead) (fun a => fn "os.read" [.int 0, .int 1024]) := refutedBy ptmRead_iff (.int 3) ptmW
theorem ptmRead_wrong3 : ¬Law (PtmRead) (fun a => (do let _ ← ptmRead a; return bytesV [])) := refutedBy ptmRead_iff (.int 3) ptmW
/-- The two functions are exchanged. -/
theorem ptmCopy_wrong1 : ¬Law (PtmCopy) (fun a => ptmCopy { a with read := a.input, input := a.read }) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) ptmW
/-- The function that was given is not used. -/
theorem ptmCopy_wrong2 : ¬Law (PtmCopy) (fun a => ptmCopy { a with read := none }) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) (ptmW [("os.get_blocking", [.ok (.bool true)])])
theorem ptmCopy_wrong3 : ¬Law (PtmCopy) (fun a => sk "os.write" (ptmCopy a)) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) ptmW
theorem ptmCopy_wrong4 : ¬Law (PtmCopy) (fun a => (do let _ ← ptmCopy a; return bytesV [])) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) ptmW
/-- The mode is left as it was. -/
theorem ptmCopy_wrong5 : ¬Law (PtmCopy) (fun a => sk "os.set_blocking" (ptmCopy a)) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) (ptmW [("os.get_blocking", [.ok (.bool true)])])
/-- The recursive call has the default functions. -/
theorem ptmCopy_wrong6 : ¬Law (PtmCopy) (fun a => argK "_copy" (fun _ => []) (ptmCopy a)) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) (ptmW [("os.get_blocking", [.ok (.bool true)])])
/-- An exception of the recursive call is lost. -/
theorem ptmCopy_wrong7 : ¬Law (PtmCopy) (fun a => passL "ValueError" (ptmCopy a)) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) (ptmW [("os.get_blocking", [.ok (.bool true)]), ("_copy", [oops "ValueError"])])
/-- An OSError of master_read() goes on. -/
theorem ptmCopy_wrong8 : ¬Law (PtmCopy) (fun a => (do let _ ← ptmCopy a; fail (builtinX "OSError" [] (cs "x")))) := refutedBy ptmCopy_iff (⟨.int 3, some (.obj 10), some (.obj 11)⟩) (ptmW [("", [oops "OSError"]), ("select", [.ok (V.list [V.list [.int 3], V.list [], V.list []])])])
/-- The process is given, and not how it ended. -/
theorem ptmSpawn_wrong1 : ¬Law (PtmSpawn) (fun a => (do let _ ← ptmSpawn a; return .int 77)) := refutedBy ptmSpawn_iff (⟨st "sh", none, none⟩) ptmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
