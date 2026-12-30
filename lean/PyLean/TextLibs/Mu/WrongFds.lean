import PyLean.TextLibs.Mu.WrongFin

/-! Lib/multiprocessing/util.py: wrong functions that the laws of Mu/Fds.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ForkAwareThreadLock and ForkAwareLocal -/
def LockInitL (p : V → M V) : Prop := Obeys LockInitAt p
def lkW (r : List (String × List A) := []) : World := slW [("_lock", o 2)] r
theorem lockInit_wrong1 : ¬LockInitL (fun a => altered (renamed "threading.Lock" fun c => { c with fn := cs "threading.RLock" }) (lockInit a)) := wr lockInit_iff me1 lkW (by decide +kernel)
theorem lockInit_wrong2 : ¬LockInitL (fun a => skip "register_after_fork" (lockInit a)) := wr lockInit_iff me1 lkW (by decide +kernel)
theorem lockInit_wrong3 : ¬LockInitL (fun a => noSet "release" (lockInit a)) := wr lockInit_iff me1 lkW (by decide +kernel)
/-- After a fork __init__ runs again. -/
theorem lockInit_wrong4 : ¬LockInitL (fun a => reArg "register_after_fork" (fun l => l.take 1 ++ [cls "__init__"]) (lockInit a)) := wr lockInit_iff me1 lkW (by decide +kernel)
theorem lockInit_wrong5 : ¬LockInitL (fun a => attrAs "acquire" "release" (lockInit a)) := wr lockInit_iff me1 lkW (by decide +kernel)
def LockReinitL (p : V → M V) : Prop := Obeys LockReinitAt p
theorem lockReinit_wrong1 : ¬LockReinitL (fun a => do meth (← readP a "_lock") "_at_fork_reinit") := wr lockReinit_iff me1 (lkW [("_at_fork_reinit", [o 5])]) (by decide +kernel)
/-- The lock is let go, or replaced by a new one: acquire and release would stay those of the old one. -/
theorem lockReinit_wrong2 : ¬LockReinitL (fun a => nowMeth [("_at_fork_reinit", "release")] (lockReinit a)) := wr lockReinit_iff me1 lkW (by decide +kernel)
theorem lockReinit_wrong3 : ¬LockReinitL (fun a => do let _ ← setV a "_lock" (← call "threading.Lock"); return .none) := wr lockReinit_iff me1 lkW (by decide +kernel)
theorem lockReinit_wrong4 : ¬LockReinitL (fun a => passes "RuntimeError" (lockReinit a)) := wr lockReinit_iff me1 (lkW [("_at_fork_reinit", [exc "RuntimeError"])]) (by decide +kernel)
def LockEnterL (p : V → M V) : Prop := Obeys LockEnterAt p
theorem lockEnter_wrong1 : ¬LockEnterL (fun a => nowMeth [("__enter__", "acquire")] (lockEnter a)) := wr lockEnter_iff me1 lkW (by decide +kernel)
theorem lockEnter_wrong2 : ¬LockEnterL (fun a => onAnswer (fun _ => a) (lockEnter a)) := wr lockEnter_iff me1 (lkW [("__enter__", [yes])]) (by decide +kernel)
theorem lockEnter_wrong3 : ¬LockEnterL (fun a => give0 (lockEnter a)) := wr lockEnter_iff me1 (lkW [("__enter__", [yes])]) (by decide +kernel)
theorem lockEnter_wrong4 : ¬LockEnterL (fun a => passes "RuntimeError" (lockEnter a)) := wr lockEnter_iff me1 (lkW [("__enter__", [exc "RuntimeError"])]) (by decide +kernel)
def LockExitL (p : V × List V → M V) : Prop := Obeys LockExitAt p
def exA : V × List V := (me1, [cls "ValueError", .obj 8, .obj 9])
theorem lockExit_wrong1 : ¬LockExitL (fun a => lockExit (a.1, [])) := wr lockExit_iff exA lkW (by decide +kernel)
theorem lockExit_wrong2 : ¬LockExitL (fun a => lockExit (a.1, [.none, .none, .none])) := wr lockExit_iff exA lkW (by decide +kernel)
/-- A true answer, which stops the exception, is dropped. -/
theorem lockExit_wrong3 : ¬LockExitL (fun a => give0 (lockExit a)) := wr lockExit_iff exA (lkW [("__exit__", [yes])]) (by decide +kernel)
theorem lockExit_wrong4 : ¬LockExitL (fun a => passes "RuntimeError" (lockExit a)) := wr lockExit_iff exA (lkW [("__exit__", [exc "RuntimeError"])]) (by decide +kernel)
def LocalInitL (p : V → M V) : Prop := Obeys LocalInitAt p
theorem localInit_wrong1 : ¬LocalInitL (fun a => skip "register_after_fork" (localInit a)) := wr localInit_iff me1 lkW (by decide +kernel)
theorem localInit_wrong2 : ¬LocalInitL (fun a => reArg "register_after_fork" List.reverse (localInit a)) := wr localInit_iff me1 lkW (by decide +kernel)
theorem localInit_wrong3 : ¬LocalInitL (fun a => reArg "register_after_fork" (fun l => l.take 1 ++ [cls "clear"]) (localInit a)) := wr localInit_iff me1 lkW (by decide +kernel)
def LocalClearL (p : V → M V) : Prop := Obeys LocalClearAt p
def lcW (r : A := ok) : World := slW [("__dict__", o 2)] [("clear", [r])]
theorem localClear_wrong1 : ¬LocalClearL (fun _ => return .none) := wr localClear_iff me1 lcW (by decide +kernel)
theorem localClear_wrong2 : ¬LocalClearL (fun a => do setV a "__dict__" (← newM 0 (.dict .nil))) := wr localClear_iff me1 lcW (by decide +kernel)
theorem localClear_wrong3 : ¬LocalClearL (fun a => passes "RuntimeError" (localClear a)) := wr localClear_iff me1 (lcW (exc "RuntimeError")) (by decide +kernel)
def LocalReduceL (p : V → M V) : Prop := Obeys LocalReduceAt p
def tyW : World := slW [] [("type", [o 5])]
theorem localReduce_wrong1 : ¬LocalReduceL (fun a => do return V.list [← call "type" [a]]) := wr localReduce_iff me1 tyW (by decide +kernel)
theorem localReduce_wrong2 : ¬LocalReduceL (fun a => do return V.list [← call "type" [a], V.list [a]]) := wr localReduce_iff me1 tyW (by decide +kernel)
/-- The class of a subclass is lost. -/
theorem localReduce_wrong3 : ¬LocalReduceL (fun _ => return V.list [cls "ForkAwareLocal", V.list []]) := wr localReduce_iff me1 tyW (by decide +kernel)

/-! ### close_all_fds_except -/
def CloseAllL (p : V × Int → M V) : Prop := Obeys CloseAllAt p
def nums (l : List Int) : V := V.list (l.map .int)
/-- The descriptors below the first one stay open; or those above the last one. -/
theorem closeAll_wrong1 : ¬CloseAllL (fun a => do rangesM (← sortV ((← iterZ a.1) ++ [.int a.2]))) := wr closeAll_iff (nums [3, 7], 256) (slW []) (by decide +kernel)
theorem closeAll_wrong2 : ¬CloseAllL (fun a => do rangesM (← sortV ((← iterZ a.1) ++ [.int (-1)]))) := wr closeAll_iff (nums [3, 7], 256) (slW []) (by decide +kernel)
/-- They are not put in order. -/
theorem closeAll_wrong3 : ¬CloseAllL (fun a => do rangesM (.int (-1) :: (← iterZ a.1) ++ [.int a.2])) := wr closeAll_iff (nums [7, 3], 256) (slW []) (by decide +kernel)
/-- The descriptor itself is closed too. -/
theorem closeAll_wrong4 : ¬CloseAllL (fun a => reArg "os.closerange" (fun l => match l with | [.int x, y] => [.int (x - 1), y] | l => l) (closeAll a)) := wr closeAll_iff (nums [3], 256) (slW []) (by decide +kernel)
/-- One that is too large is let through. -/
theorem closeAll_wrong5 : ¬CloseAllL (fun a => do rangesM (← sortV ((← iterZ a.1) ++ [.int (-1), .int a.2]))) := wr closeAll_iff (nums [300], 256) (slW []) (by decide +kernel)
theorem closeAll_wrong6 : ¬CloseAllL (fun a => closeAll (a.1, 256)) := wr closeAll_iff (nums [3], 1024) (slW []) (by decide +kernel)

/-! ### _close_stdin and _flush_std_streams -/
def CloseStdinL (p : Unit → M V) : Prop := Obeys CloseStdinAt p
def csW (i : A := o 2) (cl : A := ok) (op : A := int 3) (f : A := o 5) : World := slW [("stdin", i), ("devnull", txt "/dev/null"), ("O_RDONLY", int 0)] [("close", [cl]), ("os.open", [op]), ("open", [f])]
/-- Without a stdin a new one is made. -/
theorem closeStdin_wrong1 : ¬CloseStdinL (fun _ => turned "OSError" .none openNull) := wr closeStdin_iff () (csW (.ok .none)) (by decide +kernel)
/-- An error of close(), or of os.open(), goes on. -/
theorem closeStdin_wrong2 : ¬CloseStdinL (fun _ => do let _ ← readP sysV "stdin"; let _ ← stream "stdin" "close"; openNull) := wr closeStdin_iff () (csW (cl := exc "ValueError")) (by decide +kernel)
theorem closeStdin_wrong3 : ¬CloseStdinL (fun _ => do let _ ← readP sysV "stdin"; let _ ← stream "stdin" "close"; openNull) := wr closeStdin_iff () (csW (op := exc "OSError")) (by decide +kernel)
/-- After a failure of open() the descriptor stays open. -/
theorem closeStdin_wrong4 : ¬CloseStdinL (fun a => skip "os.close" (closeStdin a)) := wr closeStdin_iff () (csW (f := exc "ValueError")) (by decide +kernel)
/-- `closefd=False` is left out; or the encoding. -/
theorem closeStdin_wrong5 : ¬CloseStdinL (fun a => altered (fun c => if c.fn = cs "open" then { c with kw := c.kw.take 1 } else c) (closeStdin a)) := wr closeStdin_iff () csW (by decide +kernel)
theorem closeStdin_wrong6 : ¬CloseStdinL (fun a => altered (fun c => if c.fn = cs "open" then { c with kw := c.kw.drop 1 } else c) (closeStdin a)) := wr closeStdin_iff () csW (by decide +kernel)
/-- sys.stdin is not set. -/
theorem closeStdin_wrong7 : ¬CloseStdinL (fun a => noSet "stdin" (closeStdin a)) := wr closeStdin_iff () csW (by decide +kernel)
/-- Every exception is swallowed. -/
theorem closeStdin_wrong8 : ¬CloseStdinL (fun a => passes "TypeError" (closeStdin a)) := wr closeStdin_iff () (csW (cl := exc "TypeError")) (by decide +kernel)
def FlushStdL (p : Unit → M V) : Prop := Obeys FlushStdAt p
def flW (r : List A := [ok]) : World := slW [("stdout", o 2), ("stderr", o 3)] [("flush", r)]
theorem flushStd_wrong1 : ¬FlushStdL (fun _ => turned "ValueError" .none (stream "stdout" "flush")) := wr flushStd_iff () flW (by decide +kernel)
theorem flushStd_wrong2 : ¬FlushStdL (fun _ => do let _ ← flushErr; turned "ValueError" .none (stream "stdout" "flush")) := wr flushStd_iff () flW (by decide +kernel)
/-- After an error of stdout, stderr is passed over. -/
theorem flushStd_wrong3 : ¬FlushStdL (fun _ => turned "ValueError" .none (do let _ ← stream "stdout" "flush"; let _ ← stream "stderr" "flush"; return .none)) := wr flushStd_iff () (flW [exc "ValueError", ok]) (by decide +kernel)
/-- A stream that is None is an error; or an OSError is swallowed. -/
theorem flushStd_wrong4 : ¬FlushStdL (fun _ => do let _ ← stream "stdout" "flush"; let _ ← stream "stderr" "flush"; return .none) := wr flushStd_iff () (slW [("stdout", .ok .none), ("stderr", o 3)]) (by decide +kernel)
theorem flushStd_wrong5 : ¬FlushStdL (fun a => passes "OSError" (flushStd a)) := wr flushStd_iff () (flW [exc "OSError"]) (by decide +kernel)

/-! ### spawnv_passfds, close_fds, _cleanup_tests -/
def SpawnvL (p : V × V × V → M V) : Prop := Obeys SpawnvAt p
def spA (l : List Int := [7, 3]) : V × V × V := (st "/bin/x", V.list [st "x"], nums l)
def spW (r : A := int 99) : World := slW [] [("os.pipe", [tuple [.int 10, .int 11]]), ("_posixsubprocess.fork_exec", [r])]
def forkArgs (i : Nat) (v : V) : List V → List V := fun l => l.set i v
theorem spawnv_wrong1 : ¬SpawnvL (fun a => reArg "_posixsubprocess.fork_exec" (forkArgs 3 (nums [7, 3])) (spawnv a)) := wr spawnv_iff spA spW (by decide +kernel)
/-- The descriptors of the parent are not closed in the child. -/
theorem spawnv_wrong2 : ¬SpawnvL (fun a => reArg "_posixsubprocess.fork_exec" (forkArgs 2 (.bool false)) (spawnv a)) := wr spawnv_iff spA spW (by decide +kernel)
/-- The two ends of the pipe stay open; or they do after a failure of fork_exec() only. -/
theorem spawnv_wrong3 : ¬SpawnvL (fun a => skip "os.close" (spawnv a)) := wr spawnv_iff spA spW (by decide +kernel)
theorem spawnv_wrong4 : ¬SpawnvL (fun a w s => match spawnv a w s with | (.error e, t) => (.error e, { t with log := t.log.filter fun c => c.fn ≠ cs "os.close" }) | r => r) := wr spawnv_iff spA (spW (exc "OSError")) (by decide +kernel)
/-- The path is not made a list; or the path and the arguments change places. -/
theorem spawnv_wrong5 : ¬SpawnvL (fun a => reArg "_posixsubprocess.fork_exec" (forkArgs 1 a.1) (spawnv a)) := wr spawnv_iff spA spW (by decide +kernel)
theorem spawnv_wrong6 : ¬SpawnvL (fun a => spawnv (a.2.1, a.1, a.2.2)) := wr spawnv_iff spA spW (by decide +kernel)
/-- The number of the process is not given. -/
theorem spawnv_wrong7 : ¬SpawnvL (fun a => give0 (spawnv a)) := wr spawnv_iff spA spW (by decide +kernel)
def CloseFdsL (p : List V → M V) : Prop := Obeys CloseFdsAt p
theorem closeFds_wrong1 : ¬CloseFdsL (fun a => closeFds (a.take 1)) := wr closeFds_iff [.int 3, .int 4] (slW []) (by decide +kernel)
theorem closeFds_wrong2 : ¬CloseFdsL (fun a => closeFds a.reverse) := wr closeFds_iff [.int 3, .int 4] (slW []) (by decide +kernel)
theorem closeFds_wrong3 : ¬CloseFdsL (fun a => passes "OSError" (closeFds a)) := wr closeFds_iff [.int 3, .int 4] (slW [] [("os.close", [exc "OSError"])]) (by decide +kernel)
def CleanTestsL (p : Unit → M V) : Prop := Obeys CleanTestsAt p
def ctW (r : List (String × List A) := []) : World := slW [("_forkserver", o 2), ("_resource_tracker", o 3)] r
theorem cleanTests_wrong1 : ¬CleanTestsL (fun a => skip "_run_finalizers" (cleanTests a)) := wr cleanTests_iff () ctW (by decide +kernel)
theorem cleanTests_wrong2 : ¬CleanTestsL (fun a => skip "process._cleanup" (cleanTests a)) := wr cleanTests_iff () ctW (by decide +kernel)
theorem cleanTests_wrong3 : ¬CleanTestsL (fun a => skip "_stop" (cleanTests a)) := wr cleanTests_iff () ctW (by decide +kernel)
theorem cleanTests_wrong4 : ¬CleanTestsL (fun a => reArg "_run_finalizers" (fun _ => [.int 0]) (cleanTests a)) := wr cleanTests_iff () ctW (by decide +kernel)
theorem cleanTests_wrong5 : ¬CleanTestsL (fun a => passes "ImportError" (cleanTests a)) := wr cleanTests_iff () (ctW [("import", [exc "ImportError"])]) (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu
