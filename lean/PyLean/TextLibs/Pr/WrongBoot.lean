import PyLean.TextLibs.Pr.Boot
import PyLean.TextLibs.Pr.WrongProc

/-! Lib/multiprocessing/process.py: wrong functions that the laws of Pr/Boot.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def reW (code : A := int 0) (shown : A := int 0) (closed : A := no) (pid : Int := 100) (p : A := o 7) : World := slW [("_closed", closed), ("_parent_pid", int 100), ("_popen", p), ("pid", int 9), ("_name", txt "P"), ("__name__", txt "Process"), ("daemon", yes)] [("os.getpid", [int pid]), ("poll", [code]), ("get", [shown]), ("type", [o 5])]
/-- run() ends with r, and the code of a SystemExit is c. -/
def boW (r : A := ok) (c : A := ok) : World := slW [("_start_method", txt "spawn"), ("name", txt "P"), ("_HAVE_THREAD_NATIVE_ID", yes)] [("run", [r]), ("exc.code", [c]), ("itertools.count", [o 70]), ("set", [o 71]), ("_ParentProcess", [o 72]), ("threading.main_thread", [o 73])]
def exX : A := .error ⟨[cs "SystemExit", cs "BaseException", cs "object"], []⟩
def miW : World := slW [] [("os.urandom", [.ok (bytesV (cs "r"))]), ("AuthenticationString", [o 5])]
/-- The pid is not shown. -/
theorem repr_wrong1 : ¬Law ReprAt (fun a => do let v ← reprM a; if v = st "<Process name='P' pid=9 parent=100 stopped exitcode=0 daemon>" then return st "<Process name='P' parent=100 stopped exitcode=0 daemon>" else return v) := no_lawG reprM_iff GP 60 me1 reW gW (by decide +kernel)
/-- The daemon is not shown. -/
theorem repr_wrong2 : ¬Law ReprAt (fun a => seeA "daemon" no (reprM a)) := no_lawG reprM_iff GP 60 me1 reW gW (by decide +kernel)
/-- The number and not the name of the exit code -/
theorem repr_wrong3 : ¬Law ReprAt (fun a => hear "get" (int (-9)) (reprM a)) := no_lawG reprM_iff GP 60 me1 (reW (code := int (-9)) (shown := txt "-SIGKILL")) gW (by decide +kernel)
/-- The current process is asked for its exit code. -/
theorem repr_wrong4 : ¬Law ReprAt (fun a => do let _ ← me (← rd a "_popen") "poll"; reprM a) := no_lawG reprM_iff GP 60 me1 reW gMe (by decide +kernel)
/-- A closed one is 'stopped'. -/
theorem repr_wrong5 : ¬Law ReprAt (fun a => seeA "_closed" no (reprM a)) := no_lawG reprM_iff GP 60 me1 (reW (closed := yes)) gW (by decide +kernel)
/-- One of another process is 'started'. -/
theorem repr_wrong6 : ¬Law ReprAt (fun a => hear "os.getpid" (int 100) (reprM a)) := no_lawG reprM_iff GP 60 me1 (reW (pid := 5)) gW (by decide +kernel)
/-- One that is not started is 'started'. -/
theorem repr_wrong7 : ¬Law ReprAt (fun a => do let v ← reprM a; if v = st "<Process name='P' parent=100 initial daemon>" then return st "<Process name='P' parent=100 started daemon>" else return v) := no_lawG reprM_iff GP 60 me1 (reW (p := ok)) gW (by decide +kernel)
/-- An exit code of 0 is not shown. -/
theorem repr_wrong8 : ¬Law ReprAt (fun a => do let v ← reprM a; if v = st "<Process name='P' pid=9 parent=100 stopped exitcode=0 daemon>" then return st "<Process name='P' pid=9 parent=100 stopped daemon>" else return v) := no_lawG reprM_iff GP 60 me1 reW gW (by decide +kernel)
/-- %s and not %r for the name -/
theorem repr_wrong9 : ¬Law ReprAt (fun a => do let v ← reprM a; if v = st "<Process name='P' pid=9 parent=100 stopped exitcode=0 daemon>" then return st "<Process name=P pid=9 parent=100 stopped exitcode=0 daemon>" else return v) := no_lawG reprM_iff GP 60 me1 reW gW (by decide +kernel)
/-- The start method is not fixed. -/
theorem boot_wrong1 : ¬Law BootAt (fun a => sk "context._force_start_method" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- The sentinel of the parent is dropped. -/
theorem boot_wrong2 : ¬Law BootAt (fun a => boot (a.1, none)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- The children of the parent are kept. -/
theorem boot_wrong3 : ¬Law BootAt (fun a => hear "set" (o 93) (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- The counter goes on. -/
theorem boot_wrong4 : ¬Law BootAt (fun a => hear "itertools.count" (o 92) (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- _after_fork() is left out. -/
theorem boot_wrong5 : ¬Law BootAt (fun a => sk "_after_fork" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- run() is left out. -/
theorem boot_wrong6 : ¬Law BootAt (fun a => sk "run" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- SystemExit(None) is a failure. -/
theorem boot_wrong7 : ¬Law BootAt (fun a => do let v ← boot a; if v = .int 0 then return .int 1 else return v) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW exX ok) gW (by decide +kernel)
/-- SystemExit('bye') is 0. -/
theorem boot_wrong8 : ¬Law BootAt (fun a => andV (.int 0) (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW exX (txt "bye")) gW (by decide +kernel)
/-- Its text is not written. -/
theorem boot_wrong9 : ¬Law BootAt (fun a => sk "write" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW exX (txt "bye")) gW (by decide +kernel)
/-- An exit code is always 1. -/
theorem boot_wrong10 : ¬Law BootAt (fun a => andV (.int 1) (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW exX (int 3)) gW (by decide +kernel)
/-- An exception goes on. -/
theorem boot_wrong11 : ¬Law BootAt (fun a => do let v ← boot a; if v = .int 1 then fail (osErr "x") else return v) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW ose) gW (by decide +kernel)
/-- No traceback -/
theorem boot_wrong12 : ¬Law BootAt (fun a => sk "traceback.print_exc" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW ose) gW (by decide +kernel)
/-- The threads are not waited for. -/
theorem boot_wrong13 : ¬Law BootAt (fun a => sk "threading._shutdown" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) boW gW (by decide +kernel)
/-- After a failure the streams are not flushed. -/
theorem boot_wrong14 : ¬Law BootAt (fun a => sk "util._flush_std_streams" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW ose) gW (by decide +kernel)
/-- The exception that is handled is not to be seen. -/
theorem boot_wrong15 : ¬Law BootAt (fun a => nk "traceback.print_exc" (boot a)) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW ose) gW (by decide +kernel)
/-- A KeyboardInterrupt goes on. -/
theorem boot_wrong16 : ¬Law BootAt (fun a => do let v ← boot a; if v = .int 1 then fail ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩ else return v) := no_lawG boot_iff GP 60 ((me1, some (.obj 5))) (boW halt) gW (by decide +kernel)
/-- The finalizers of the parent stay. -/
theorem forked_wrong1 : ¬Law ForkedAt (fun a => sk "util._finalizer_registry.clear" (forked a)) := no_lawG forked_iff GP 60 () w0 gW (by decide +kernel)
/-- What is registered is not run. -/
theorem forked_wrong2 : ¬Law ForkedAt (fun a => sk "util._run_after_forkers" (forked a)) := no_lawG forked_iff GP 60 () w0 gW (by decide +kernel)
/-- First run, then cleared -/
theorem forked_wrong3 : ¬Law ForkedAt (fun _ => do let _ ← fn "import" [st ".", V.list [st "util"]]; let _ ← fn "util._run_after_forkers"; let _ ← fn "util._finalizer_registry.clear"; return .none) := no_lawG forked_iff GP 60 () w0 gW (by decide +kernel)
/-- It is always allowed. -/
theorem keyReduce_wrong1 : ¬Law KeyReduceAt (fun t => hear "make" (o 5) (keyReduce t)) := no_lawG keyReduce_iff GP 60 (cs "k") (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [ok])]) gW (by decide +kernel)
/-- Never -/
theorem keyReduce_wrong2 : ¬Law KeyReduceAt (fun t => hear "make" ok (keyReduce t)) := no_lawG keyReduce_iff GP 60 (cs "k") (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [o 5])]) gW (by decide +kernel)
/-- Plain bytes come out. -/
theorem keyReduce_wrong3 : ¬Law KeyReduceAt (fun t => do let _ ← keyReduce t; return V.list [cls "bytes", V.list [bytesV t]]) := no_lawG keyReduce_iff GP 60 (cs "k") (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [o 5])]) gW (by decide +kernel)
/-- The key is lost. -/
theorem keyReduce_wrong4 : ¬Law KeyReduceAt (fun _ => keyReduce []) := no_lawG keyReduce_iff GP 60 (cs "k") (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [o 5])]) gW (by decide +kernel)
/-- The sentinel is dropped. -/
theorem parentInit_wrong1 : ¬Law ParentInitAt (fun a => parentInit (a.1, a.2.1, a.2.2.1, .none)) := no_lawG parentInit_iff GP 60 ((me1, st "n", .int 5, .obj 7)) w0 gW (by decide +kernel)
/-- name and pid change places. -/
theorem parentInit_wrong2 : ¬Law ParentInitAt (fun a => parentInit (a.1, a.2.2.1, a.2.1, a.2.2.2)) := no_lawG parentInit_iff GP 60 ((me1, st "n", .int 5, .obj 7)) w0 gW (by decide +kernel)
/-- The pid is that of its parent. -/
theorem parentInit_wrong3 : ¬Law ParentInitAt (fun a => setTo "_parent_pid" a.2.2.1 (parentInit a)) := no_lawG parentInit_iff GP 60 ((me1, st "n", .int 5, .obj 7)) w0 gW (by decide +kernel)
/-- No configuration -/
theorem parentInit_wrong4 : ¬Law ParentInitAt (fun a => ns "_config" (parentInit a)) := no_lawG parentInit_iff GP 60 ((me1, st "n", .int 5, .obj 7)) w0 gW (by decide +kernel)
/-- The wrong way round -/
theorem parentAlive_wrong1 : ¬Law ParentAliveAt (fun a => do let b ← is (← waitFor1 a (.int 0)); return .bool b) := no_lawG parentAlive_iff GP 60 me1 (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [no])]) gW (by decide +kernel)
/-- It waits without a limit. -/
theorem parentAlive_wrong2 : ¬Law ParentAliveAt (fun a => do let b ← is (← waitFor1 a .none); return .bool (!b)) := no_lawG parentAlive_iff GP 60 me1 (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [no])]) gW (by decide +kernel)
/-- Always true -/
theorem parentAlive_wrong3 : ¬Law ParentAliveAt (fun a => andV (.bool true) (parentAlive a)) := no_lawG parentAlive_iff GP 60 me1 (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [yes])]) gW (by decide +kernel)
/-- An error is not reported. -/
theorem parentAlive_wrong4 : ¬Law ParentAliveAt (fun a => passL "OSError" (parentAlive a)) := no_lawG parentAlive_iff GP 60 me1 (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [ose])]) gW (by decide +kernel)
/-- Another attribute -/
theorem parentIdent_wrong1 : ¬Law (OwnFieldAt "_pid") (ownField "_parent_pid") := no_lawG ownField_iff GP 60 me1 w0 gW (by decide +kernel)
/-- That of the base class -/
theorem parentIdent_wrong2 : ¬Law (OwnFieldAt "_pid") (identGet) := no_lawG ownField_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A missing one is None. -/
theorem parentIdent_wrong3 : ¬Law (OwnFieldAt "_pid") (fun a => passL "AttributeError" (ownField "_pid" a)) := no_lawG ownField_iff GP 60 me1 (slW [("_pid", err "AttributeError")] []) gW (by decide +kernel)
/-- The time limit is dropped. -/
theorem parentJoin_wrong1 : ¬Law ParentJoinAt (fun a => parentJoin (a.1, none)) := no_lawG parentJoin_iff GP 60 ((me1, some (.int 3))) (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [no])]) gW (by decide +kernel)
/-- It does not wait. -/
theorem parentJoin_wrong2 : ¬Law ParentJoinAt (fun a => parentJoin (a.1, some (dflt a.2 (.int 0)))) := no_lawG parentJoin_iff GP 60 ((me1, none)) (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [no])]) gW (by decide +kernel)
/-- The answer of wait() is given. -/
theorem parentJoin_wrong3 : ¬Law ParentJoinAt (fun a => waitFor1 a.1 (dflt a.2 .none)) := no_lawG parentJoin_iff GP 60 ((me1, some (.int 3))) (slW [] [("import", [.ok (V.list [st "make"])]), ("make", [yes])]) gW (by decide +kernel)
/-- A shorter key -/
theorem mainInit_wrong1 : ¬Law MainInitAt (fun a => argF "os.urandom" (fun _ => [.int 16]) (mainInit a)) := no_lawG mainInit_iff GP 60 me1 miW gW (by decide +kernel)
/-- The key is plain bytes. -/
theorem mainInit_wrong2 : ¬Law MainInitAt (fun a => sk "AuthenticationString" (mainInit a)) := no_lawG mainInit_iff GP 60 me1 miW gW (by decide +kernel)
/-- Another name -/
theorem mainInit_wrong3 : ¬Law MainInitAt (fun a => setTo "_name" (st "Process-1") (mainInit a)) := no_lawG mainInit_iff GP 60 me1 miW gW (by decide +kernel)
/-- No configuration -/
theorem mainInit_wrong4 : ¬Law MainInitAt (fun a => ns "_config" (mainInit a)) := no_lawG mainInit_iff GP 60 me1 miW gW (by decide +kernel)
/-- It is closed as another one. -/
theorem mainClose_wrong1 : ¬Law MainCloseAt (closeM) := no_lawG mainClose_iff GP 60 me1 w0 gW (by decide +kernel)
/-- An error -/
theorem mainClose_wrong2 : ¬Law MainCloseAt (fun _ => fail (builtinX "ValueError" [] (cs runningT))) := no_lawG mainClose_iff GP 60 me1 w0 gW (by decide +kernel)
/-- _closed is set. -/
theorem mainClose_wrong3 : ¬Law MainCloseAt (fun a => do let _ ← sets a "_closed" (.bool true); return .none) := no_lawG mainClose_iff GP 60 me1 w0 gW (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr
