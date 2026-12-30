import PyLean.TextLibs.Cx.Base
import PyLean.TextLibs.Sy.WrongSem

/-! Lib/multiprocessing/context.py: wrong functions that the laws of Cx/Base.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- What is imported is called make. -/
def mkW (r : A := o 9) (run : A := o 8) : World := slW [] [("import", [.ok (V.list [st "make"])]), ("get_context", [o 5]), ("make", [r]), ("start", [run])]
/-- getattr() with a default gives r. -/
def g3 (r : A) (w : World) : World := { w with run := fun c s => if c.fn = cs "getattr" ∧ c.args.length = 3 then (r, s.attrs) else w.run c s }
def cpW (r : A) : World := slW [] [("os.cpu_count", [r])]
def frW (m : A := txt "spawn") (frozen : A := yes) : World := g3 frozen <| slW [] [("get_start_method", [m]), ("import", [.ok (V.list [st "make"])])]
def gcA : V × Option V := (me1, some (st "forkserver"))
/-- The global reduction is the object 6; there is none. -/
def rS : S := have_ [("context.reduction", .obj 6)]
def s0 : S := have_ []
def gRed : M V := heldM "context.reduction" (noGlobalX "reduction")
/-- The context is not given. -/
theorem lock_wrong1 : ¬Law (BareAt "synchronize" "Lock") (fun a => nk "make" (bare "synchronize" "Lock" a)) := refutedBy bare_iff me1 mkW
/-- self is given and not self.get_context(). -/
theorem lock_wrong2 : ¬Law (BareAt "synchronize" "Lock") (fun a => hear "get_context" (.ok a) (bare "synchronize" "Lock" a)) := refutedBy bare_iff me1 mkW
/-- Nothing is given back. -/
theorem lock_wrong3 : ¬Law (BareAt "synchronize" "Lock") (fun a => andV .none (bare "synchronize" "Lock" a)) := refutedBy bare_iff me1 mkW
/-- Another class -/
theorem lock_wrong4 : ¬Law (BareAt "synchronize" "Lock") (bare "synchronize" "RLock") := refutedBy bare_iff me1 mkW
/-- The context is not given. -/
theorem rlock_wrong1 : ¬Law (BareAt "synchronize" "RLock") (fun a => nk "make" (bare "synchronize" "RLock" a)) := refutedBy bare_iff me1 mkW
/-- self is given and not self.get_context(). -/
theorem rlock_wrong2 : ¬Law (BareAt "synchronize" "RLock") (fun a => hear "get_context" (.ok a) (bare "synchronize" "RLock" a)) := refutedBy bare_iff me1 mkW
/-- Nothing is given back. -/
theorem rlock_wrong3 : ¬Law (BareAt "synchronize" "RLock") (fun a => andV .none (bare "synchronize" "RLock" a)) := refutedBy bare_iff me1 mkW
/-- Another class -/
theorem rlock_wrong4 : ¬Law (BareAt "synchronize" "RLock") (bare "synchronize" "Lock") := refutedBy bare_iff me1 mkW
/-- The context is not given. -/
theorem event_wrong1 : ¬Law (BareAt "synchronize" "Event") (fun a => nk "make" (bare "synchronize" "Event" a)) := refutedBy bare_iff me1 mkW
/-- self is given and not self.get_context(). -/
theorem event_wrong2 : ¬Law (BareAt "synchronize" "Event") (fun a => hear "get_context" (.ok a) (bare "synchronize" "Event" a)) := refutedBy bare_iff me1 mkW
/-- Nothing is given back. -/
theorem event_wrong3 : ¬Law (BareAt "synchronize" "Event") (fun a => andV .none (bare "synchronize" "Event" a)) := refutedBy bare_iff me1 mkW
/-- Another class -/
theorem event_wrong4 : ¬Law (BareAt "synchronize" "Event") (bare "synchronize" "Condition") := refutedBy bare_iff me1 mkW
/-- The context is not given. -/
theorem simpleQueue_wrong1 : ¬Law (BareAt "queues" "SimpleQueue") (fun a => nk "make" (bare "queues" "SimpleQueue" a)) := refutedBy bare_iff me1 mkW
/-- self is given and not self.get_context(). -/
theorem simpleQueue_wrong2 : ¬Law (BareAt "queues" "SimpleQueue") (fun a => hear "get_context" (.ok a) (bare "queues" "SimpleQueue" a)) := refutedBy bare_iff me1 mkW
/-- Nothing is given back. -/
theorem simpleQueue_wrong3 : ¬Law (BareAt "queues" "SimpleQueue") (fun a => andV .none (bare "queues" "SimpleQueue" a)) := refutedBy bare_iff me1 mkW
/-- Another class -/
theorem simpleQueue_wrong4 : ¬Law (BareAt "queues" "SimpleQueue") (bare "queues" "Queue") := refutedBy bare_iff me1 mkW
/-- The context is not given. -/
theorem condition_wrong1 : ¬Law (WithOneAt "synchronize" "Condition" .none) (fun a => nk "make" (withOne "synchronize" "Condition" .none a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- self is given and not self.get_context(). -/
theorem condition_wrong2 : ¬Law (WithOneAt "synchronize" "Condition" .none) (fun a => hear "get_context" (.ok a.1) (withOne "synchronize" "Condition" .none a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Nothing is given back. -/
theorem condition_wrong3 : ¬Law (WithOneAt "synchronize" "Condition" .none) (fun a => andV .none (withOne "synchronize" "Condition" .none a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another class -/
theorem condition_wrong4 : ¬Law (WithOneAt "synchronize" "Condition" .none) (withOne "synchronize" "Event" .none) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another default -/
theorem condition_wrong5 : ¬Law (WithOneAt "synchronize" "Condition" .none) (withOne "synchronize" "Condition" (.int 1)) := refutedBy withOne_iff ((me1, none)) mkW
/-- The argument is not given on. -/
theorem condition_wrong6 : ¬Law (WithOneAt "synchronize" "Condition" .none) (fun a => withOne "synchronize" "Condition" .none (a.1, none)) := refutedBy withOne_iff ((me1, some (.int 7))) mkW
/-- The context is not given. -/
theorem semaphore_wrong1 : ¬Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (fun a => nk "make" (withOne "synchronize" "Semaphore" (.int 1) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- self is given and not self.get_context(). -/
theorem semaphore_wrong2 : ¬Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (fun a => hear "get_context" (.ok a.1) (withOne "synchronize" "Semaphore" (.int 1) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Nothing is given back. -/
theorem semaphore_wrong3 : ¬Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (fun a => andV .none (withOne "synchronize" "Semaphore" (.int 1) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another class -/
theorem semaphore_wrong4 : ¬Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (withOne "synchronize" "BoundedSemaphore" (.int 1)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another default -/
theorem semaphore_wrong5 : ¬Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (withOne "synchronize" "Semaphore" (.int 0)) := refutedBy withOne_iff ((me1, none)) mkW
/-- The argument is not given on. -/
theorem semaphore_wrong6 : ¬Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (fun a => withOne "synchronize" "Semaphore" (.int 1) (a.1, none)) := refutedBy withOne_iff ((me1, some (.int 7))) mkW
/-- The context is not given. -/
theorem bounded_wrong1 : ¬Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (fun a => nk "make" (withOne "synchronize" "BoundedSemaphore" (.int 1) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- self is given and not self.get_context(). -/
theorem bounded_wrong2 : ¬Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (fun a => hear "get_context" (.ok a.1) (withOne "synchronize" "BoundedSemaphore" (.int 1) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Nothing is given back. -/
theorem bounded_wrong3 : ¬Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (fun a => andV .none (withOne "synchronize" "BoundedSemaphore" (.int 1) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another class -/
theorem bounded_wrong4 : ¬Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (withOne "synchronize" "Semaphore" (.int 1)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another default -/
theorem bounded_wrong5 : ¬Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (withOne "synchronize" "BoundedSemaphore" (.int 0)) := refutedBy withOne_iff ((me1, none)) mkW
/-- The argument is not given on. -/
theorem bounded_wrong6 : ¬Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (fun a => withOne "synchronize" "BoundedSemaphore" (.int 1) (a.1, none)) := refutedBy withOne_iff ((me1, some (.int 7))) mkW
/-- The context is not given. -/
theorem queue_wrong1 : ¬Law (WithOneAt "queues" "Queue" (.int 0)) (fun a => nk "make" (withOne "queues" "Queue" (.int 0) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- self is given and not self.get_context(). -/
theorem queue_wrong2 : ¬Law (WithOneAt "queues" "Queue" (.int 0)) (fun a => hear "get_context" (.ok a.1) (withOne "queues" "Queue" (.int 0) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Nothing is given back. -/
theorem queue_wrong3 : ¬Law (WithOneAt "queues" "Queue" (.int 0)) (fun a => andV .none (withOne "queues" "Queue" (.int 0) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another class -/
theorem queue_wrong4 : ¬Law (WithOneAt "queues" "Queue" (.int 0)) (withOne "queues" "JoinableQueue" (.int 0)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another default -/
theorem queue_wrong5 : ¬Law (WithOneAt "queues" "Queue" (.int 0)) (withOne "queues" "Queue" (.int 1)) := refutedBy withOne_iff ((me1, none)) mkW
/-- The argument is not given on. -/
theorem queue_wrong6 : ¬Law (WithOneAt "queues" "Queue" (.int 0)) (fun a => withOne "queues" "Queue" (.int 0) (a.1, none)) := refutedBy withOne_iff ((me1, some (.int 7))) mkW
/-- The context is not given. -/
theorem joinable_wrong1 : ¬Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (fun a => nk "make" (withOne "queues" "JoinableQueue" (.int 0) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- self is given and not self.get_context(). -/
theorem joinable_wrong2 : ¬Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (fun a => hear "get_context" (.ok a.1) (withOne "queues" "JoinableQueue" (.int 0) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Nothing is given back. -/
theorem joinable_wrong3 : ¬Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (fun a => andV .none (withOne "queues" "JoinableQueue" (.int 0) a)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another class -/
theorem joinable_wrong4 : ¬Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (withOne "queues" "Queue" (.int 0)) := refutedBy withOne_iff ((me1, none)) mkW
/-- Another default -/
theorem joinable_wrong5 : ¬Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (withOne "queues" "JoinableQueue" (.int 1)) := refutedBy withOne_iff ((me1, none)) mkW
/-- The argument is not given on. -/
theorem joinable_wrong6 : ¬Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (fun a => withOne "queues" "JoinableQueue" (.int 0) (a.1, none)) := refutedBy withOne_iff ((me1, some (.int 7))) mkW
/-- The context is not given. -/
theorem barrier_wrong1 : ¬Law BarrierMAt (fun a => nk "make" (barrierM a)) := refutedBy barrierM_iff ((me1, .int 2, none, none)) mkW
/-- self is given and not self.get_context(). -/
theorem barrier_wrong2 : ¬Law BarrierMAt (fun a => hear "get_context" (.ok a.1) (barrierM a)) := refutedBy barrierM_iff ((me1, .int 2, none, none)) mkW
/-- Nothing is given back. -/
theorem barrier_wrong3 : ¬Law BarrierMAt (fun a => andV .none (barrierM a)) := refutedBy barrierM_iff ((me1, .int 2, none, none)) mkW
/-- action and timeout change places. -/
theorem barrier_wrong4 : ¬Law BarrierMAt (fun a => barrierM (a.1, a.2.1, a.2.2.2, a.2.2.1)) := refutedBy barrierM_iff ((me1, .int 2, some (.int 3), some (.int 4))) mkW
/-- A timeout of 0 is the default. -/
theorem barrier_wrong5 : ¬Law BarrierMAt (fun a => barrierM (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.int 0)))) := refutedBy barrierM_iff ((me1, .int 2, none, none)) mkW
/-- The context is named ctx. -/
theorem pool_wrong1 : ¬Law PoolAt (fun a => argK "make" (fun k => k.map fun p => (cs "ctx", p.2)) (poolM a)) := refutedBy poolM_iff ⟨me1, none, none, none, none⟩ mkW
/-- The context is not given. -/
theorem pool_wrong2 : ¬Law PoolAt (fun a => nk "make" (poolM a)) := refutedBy poolM_iff ⟨me1, none, none, none, none⟩ mkW
/-- maxtasksperchild is dropped. -/
theorem pool_wrong3 : ¬Law PoolAt (fun a => poolM { a with maxtasks := none }) := refutedBy poolM_iff ⟨me1, none, none, none, some (.int 5)⟩ mkW
/-- initargs is None and not (). -/
theorem pool_wrong4 : ¬Law PoolAt (fun a => poolM { a with initargs := some (dflt a.initargs .none) }) := refutedBy poolM_iff ⟨me1, none, none, none, none⟩ mkW
/-- initializer is dropped. -/
theorem pool_wrong5 : ¬Law PoolAt (fun a => poolM { a with initializer := none }) := refutedBy poolM_iff ⟨me1, none, some (.obj 5), none, none⟩ mkW
/-- The context is not given. -/
theorem value_wrong1 : ¬Law ValueAt (fun a => nk "make" (valueM a)) := refutedBy valueM_iff ((me1, st "i", [.int 3], none)) mkW
/-- self is given and not self.get_context(). -/
theorem value_wrong2 : ¬Law ValueAt (fun a => hear "get_context" (.ok a.1) (valueM a)) := refutedBy valueM_iff ((me1, st "i", [.int 3], none)) mkW
/-- Nothing is given back. -/
theorem value_wrong3 : ¬Law ValueAt (fun a => andV .none (valueM a)) := refutedBy valueM_iff ((me1, st "i", [.int 3], none)) mkW
/-- Without a lock -/
theorem value_wrong4 : ¬Law ValueAt (fun a => valueM (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.bool false)))) := refutedBy valueM_iff ((me1, st "i", [.int 3], none)) mkW
/-- The arguments for the type are dropped. -/
theorem value_wrong5 : ¬Law ValueAt (fun a => valueM (a.1, a.2.1, [], a.2.2.2)) := refutedBy valueM_iff ((me1, st "i", [.int 3], none)) mkW
/-- The context is not given. -/
theorem array_wrong1 : ¬Law ArrayAt (fun a => nk "make" (arrayM a)) := refutedBy arrayM_iff ((me1, st "i", .int 3, none)) mkW
/-- self is given and not self.get_context(). -/
theorem array_wrong2 : ¬Law ArrayAt (fun a => hear "get_context" (.ok a.1) (arrayM a)) := refutedBy arrayM_iff ((me1, st "i", .int 3, none)) mkW
/-- Nothing is given back. -/
theorem array_wrong3 : ¬Law ArrayAt (fun a => andV .none (arrayM a)) := refutedBy arrayM_iff ((me1, st "i", .int 3, none)) mkW
/-- Without a lock -/
theorem array_wrong4 : ¬Law ArrayAt (fun a => arrayM (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.bool false)))) := refutedBy arrayM_iff ((me1, st "i", .int 3, none)) mkW
/-- The lock is dropped. -/
theorem array_wrong5 : ¬Law ArrayAt (fun a => arrayM (a.1, a.2.1, a.2.2.1, none)) := refutedBy arrayM_iff ((me1, st "i", .int 3, some (.obj 6))) mkW
/-- Nothing is given back. -/
theorem pipe_wrong1 : ¬Law PipeCAt (fun a => andV .none (pipeC a)) := refutedBy pipeC_iff ((me1, none)) mkW
/-- An error is not reported. -/
theorem pipe_wrong2 : ¬Law PipeCAt (fun a => passL "OSError" (pipeC a)) := refutedBy pipeC_iff ((me1, none)) (mkW ose)
/-- One way only -/
theorem pipe_wrong3 : ¬Law PipeCAt (fun a => pipeC (a.1, some (dflt a.2 (.bool false)))) := refutedBy pipeC_iff ((me1, none)) mkW
/-- duplex is dropped. -/
theorem pipe_wrong4 : ¬Law PipeCAt (fun a => pipeC (a.1, none)) := refutedBy pipeC_iff ((me1, some (.bool false))) mkW
/-- Nothing is given back. -/
theorem rawValue_wrong1 : ¬Law RawValueAt (fun a => andV .none (rawValue a)) := refutedBy rawValue_iff ((me1, st "i", [.int 3])) mkW
/-- An error is not reported. -/
theorem rawValue_wrong2 : ¬Law RawValueAt (fun a => passL "OSError" (rawValue a)) := refutedBy rawValue_iff ((me1, st "i", [.int 3])) (mkW ose)
/-- The arguments for the type are dropped. -/
theorem rawValue_wrong3 : ¬Law RawValueAt (fun a => rawValue (a.1, a.2.1, [])) := refutedBy rawValue_iff ((me1, st "i", [.int 3])) mkW
/-- Nothing is given back. -/
theorem rawArray_wrong1 : ¬Law RawArrayAt (fun a => andV .none (rawArray a)) := refutedBy rawArray_iff ((me1, st "i", .int 3)) mkW
/-- An error is not reported. -/
theorem rawArray_wrong2 : ¬Law RawArrayAt (fun a => passL "OSError" (rawArray a)) := refutedBy rawArray_iff ((me1, st "i", .int 3)) (mkW ose)
/-- The two arguments change places. -/
theorem rawArray_wrong3 : ¬Law RawArrayAt (fun a => rawArray (a.1, a.2.2, a.2.1)) := refutedBy rawArray_iff ((me1, st "i", .int 3)) mkW
/-- RawValue in its place -/
theorem rawArray_wrong4 : ¬Law RawArrayAt (fun a => rawValue (a.1, a.2.1, [a.2.2])) := refutedBy rawArray_iff ((me1, st "i", .int 3)) mkW
/-- Nothing is given back. -/
theorem getLog_wrong1 : ¬Law GetLogAt (fun a => andV .none (getLog a)) := refutedBy getLog_iff me1 mkW
/-- An error is not reported. -/
theorem getLog_wrong2 : ¬Law GetLogAt (fun a => passL "OSError" (getLog a)) := refutedBy getLog_iff me1 (mkW ose)
/-- log_to_stderr() in its place -/
theorem getLog_wrong3 : ¬Law GetLogAt (fun _ => plainly "util" "log_to_stderr" [] []) := refutedBy getLog_iff me1 mkW
/-- Nothing is given back. -/
theorem logErr_wrong1 : ¬Law LogErrAt (fun a => andV .none (logErr a)) := refutedBy logErr_iff ((me1, none)) mkW
/-- An error is not reported. -/
theorem logErr_wrong2 : ¬Law LogErrAt (fun a => passL "OSError" (logErr a)) := refutedBy logErr_iff ((me1, none)) (mkW ose)
/-- The level is dropped. -/
theorem logErr_wrong3 : ¬Law LogErrAt (fun a => logErr (a.1, none)) := refutedBy logErr_iff ((me1, some (.int 10))) mkW
/-- Another default -/
theorem logErr_wrong4 : ¬Law LogErrAt (fun a => logErr (a.1, some (dflt a.2 (.int 0)))) := refutedBy logErr_iff ((me1, none)) mkW
/-- The answer is given back. -/
theorem setExe_wrong1 : ¬Law SetExeAt (fun a => plainly "spawn" "set_executable" [a.2] []) := refutedBy setExe_iff ((me1, st "/p")) mkW
/-- An error is not reported. -/
theorem setExe_wrong2 : ¬Law SetExeAt (fun a => passL "OSError" (setExe a)) := refutedBy setExe_iff ((me1, st "/p")) (mkW ose)
/-- The function is not called. -/
theorem setExe_wrong3 : ¬Law SetExeAt (fun a => sk "make" (setExe a)) := refutedBy setExe_iff ((me1, st "/p")) mkW
/-- self is given. -/
theorem setExe_wrong4 : ¬Law SetExeAt (fun a => quietly "spawn" "set_executable" [a.1] []) := refutedBy setExe_iff ((me1, st "/p")) mkW
/-- The answer is given back. -/
theorem setPreload_wrong1 : ¬Law SetPreloadAt (fun a => plainly "forkserver" "set_forkserver_preload" [a.2.1] [(cs "on_error", dflt a.2.2 (.str (cs "ignore")))]) := refutedBy setPreload_iff ((me1, .obj 3, none)) mkW
/-- An error is not reported. -/
theorem setPreload_wrong2 : ¬Law SetPreloadAt (fun a => passL "OSError" (setPreload a)) := refutedBy setPreload_iff ((me1, .obj 3, none)) (mkW ose)
/-- The function is not called. -/
theorem setPreload_wrong3 : ¬Law SetPreloadAt (fun a => sk "make" (setPreload a)) := refutedBy setPreload_iff ((me1, .obj 3, none)) mkW
/-- on_error is dropped. -/
theorem setPreload_wrong4 : ¬Law SetPreloadAt (fun a => nk "make" (setPreload a)) := refutedBy setPreload_iff ((me1, .obj 3, none)) mkW
/-- Another default -/
theorem setPreload_wrong5 : ¬Law SetPreloadAt (fun a => setPreload (a.1, a.2.1, some (dflt a.2.2 (st "warn")))) := refutedBy setPreload_iff ((me1, .obj 3, none)) mkW
/-- None is given. -/
theorem cpuCount_wrong1 : ¬Law CpuCountAt (fun _ => fn "os.cpu_count") := refutedBy cpuCount_iff me1 (cpW ok)
/-- One CPU for None -/
theorem cpuCount_wrong2 : ¬Law CpuCountAt (fun a => do match ← tryL (cpuCount a) ["NotImplementedError"] with | .inl _ => return .int 1 | .inr v => return v) := refutedBy cpuCount_iff me1 (cpW ok)
/-- A count of 0 is an error too. -/
theorem cpuCount_wrong3 : ¬Law CpuCountAt (fun a => do let v ← cpuCount a; if v = .int 0 then fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "cannot determine number of cpus")) else return v) := refutedBy cpuCount_iff me1 (cpW (int 0))
/-- Always one -/
theorem cpuCount_wrong4 : ¬Law CpuCountAt (fun a => andV (.int 1) (cpuCount a)) := refutedBy cpuCount_iff me1 (cpW (int 8))
/-- It is not started. -/
theorem manager_wrong1 : ¬Law ManagerAt (fun a => sk "start" (managerM a)) := refutedBy managerM_iff me1 mkW
/-- The answer of start() is given. -/
theorem manager_wrong2 : ¬Law ManagerAt (fun a => do let m ← factory "managers" "SyncManager" "ctx" a [] []; let v ← me m "start"; return v) := refutedBy managerM_iff me1 mkW
/-- The context is not given. -/
theorem manager_wrong3 : ¬Law ManagerAt (fun a => nk "make" (managerM a)) := refutedBy managerM_iff me1 mkW
/-- An error of start() is not reported. -/
theorem manager_wrong4 : ¬Law ManagerAt (fun a => passL "OSError" (managerM a)) := refutedBy managerM_iff me1 (mkW (run := ose))
/-- allow_none is not given (gh-140814). -/
theorem freeze_wrong1 : ¬Law FreezeAt (fun a => nk "get_start_method" (freezeM a)) := refutedBy freezeM_iff me1 frW
/-- No start method, and nothing is done. -/
theorem freeze_wrong2 : ¬Law FreezeAt (fun a => do let f ← fn "getattr" [cls "sys", st "frozen", .bool false]; if (← is f) = true then do let m ← me a "get_start_method" [] [(cs "allow_none", .bool true)]; if m = st "spawn" then quietly "spawn" "freeze_support" [] [] else return .none else return .none) := refutedBy freezeM_iff me1 (frW ok)
/-- Without sys.frozen too -/
theorem freeze_wrong3 : ¬Law FreezeAt (fun a => fake (fun c => decide (c.args.length = 3)) yes (freezeM a)) := refutedBy freezeM_iff me1 (frW (frozen := no))
/-- For fork too -/
theorem freeze_wrong4 : ¬Law FreezeAt (fun a => hear "get_start_method" (txt "spawn") (freezeM a)) := refutedBy freezeM_iff me1 (frW (txt "fork"))
/-- freeze_support() is not called. -/
theorem freeze_wrong5 : ¬Law FreezeAt (fun a => sk "make" (freezeM a)) := refutedBy freezeM_iff me1 frW
/-- Nothing is imported. -/
theorem allowPickling_wrong1 : ¬Law AllowPicklingAt (fun _ => return .none) := refutedBy allowPickling_iff me1 mkW
/-- The module is given. -/
theorem allowPickling_wrong2 : ¬Law AllowPicklingAt (fun _ => fn "import" [st ".", V.list [st "connection"]]) := refutedBy allowPickling_iff me1 mkW
/-- Another module -/
theorem allowPickling_wrong3 : ¬Law AllowPicklingAt (fun _ => do let _ ← fn "import" [st ".", V.list [st "reduction"]]; return .none) := refutedBy allowPickling_iff me1 mkW
/-- An ImportError is not reported. -/
theorem allowPickling_wrong4 : ¬Law AllowPicklingAt (fun a => passL "ImportError" (allowPickling a)) := refutedBy allowPickling_iff me1 (slW [] [("import", [err "ImportError"])])
/-- The names of Windows -/
theorem getCtx_wrong1 : ¬Law (GetCtxAt false) (getCtx true) := refutedBy getCtx_iff gcA w0
/-- It is not asked whether it is there. -/
theorem getCtx_wrong2 : ¬Law (GetCtxAt false) (fun a => sk "_check_available" (getCtx false a)) := refutedBy getCtx_iff gcA w0
/-- What _check_available() raises is not reported. -/
theorem getCtx_wrong3 : ¬Law (GetCtxAt false) (fun a => passL "ValueError" (getCtx false a)) := refutedBy getCtx_iff gcA (slW [] [("_check_available", [err "ValueError"])])
/-- A KeyError and not a ValueError -/
theorem getCtx_wrong4 : ¬Law (GetCtxAt false) (fun a => do match ← tryL (getCtx false a) ["ValueError"] with | .inl _ => fail (builtinX "KeyError" ["LookupError"] (cs "'x'")) | .inr v => return v) := refutedBy getCtx_iff ((me1, some (st "x"))) w0
/-- None is no method. -/
theorem getCtx_wrong5 : ¬Law (GetCtxAt false) (fun a => if dflt a.2 .none = .none then fail (builtinX "ValueError" [] (cs "cannot find context for None")) else getCtx false a) := refutedBy getCtx_iff ((me1, none)) w0
/-- The method is left out. -/
theorem getCtx_wrong6 : ¬Law (GetCtxAt false) (fun a => getCtx false (a.1, none)) := refutedBy getCtx_iff gcA w0
/-- %s and not %r -/
theorem getCtx_wrong7 : ¬Law (GetCtxAt false) (fun a => do match ← tryL (getCtx false a) ["ValueError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "cannot find context for x")) | .inr v => return v) := refutedBy getCtx_iff ((me1, some (st "x"))) w0
/-- None, when it may be -/
theorem getName_wrong1 : ¬Law GetNameAt (fun a => do if (← is (dflt a.2 (.bool false))) = true then return .none else getName a) := refutedBy getName_iff ((me1, some (.bool true))) w0
/-- Another attribute -/
theorem getName_wrong2 : ¬Law GetNameAt (fun a => asA "_name" "_start_method" (getName a)) := refutedBy getName_iff ((me1, some (.bool true))) w0
/-- A missing name is None. -/
theorem getName_wrong3 : ¬Law GetNameAt (fun a => passL "AttributeError" (getName a)) := refutedBy getName_iff ((me1, some (.bool true))) (slW [("_name", err "AttributeError")] [])
/-- With force it is done. -/
theorem setFixed_wrong1 : ¬Law SetFixedAt (fun a => do if (← is (dflt a.2.2 (.bool false))) = true then return .none else setFixed a) := refutedBy setFixed_iff ((me1, st "fork", some (.bool true))) w0
/-- A RuntimeError -/
theorem setFixed_wrong2 : ¬Law SetFixedAt (fun _ => fail (builtinX "RuntimeError" [] (cs "cannot set start method of concrete context"))) := refutedBy setFixed_iff ((me1, st "fork", some (.bool true))) w0
/-- The text of the other class -/
theorem setFixed_wrong3 : ¬Law SetFixedAt (fun _ => fail (builtinX "ValueError" [] (cs "context has already been set"))) := refutedBy setFixed_iff ((me1, st "fork", some (.bool true))) w0
/-- A missing global is an error. -/
theorem reducerGet_wrong1 : ¬Law ReducerGetAt (fun _ => lift gRed) := no_lawG reducerGet_iff ["context.reduction"] 40 me1 w0 s0 (by decide +kernel)
/-- Always None -/
theorem reducerGet_wrong2 : ¬Law ReducerGetAt (fun _ => return .none) := no_lawG reducerGet_iff ["context.reduction"] 40 me1 w0 rS (by decide +kernel)
/-- The attribute of self -/
theorem reducerGet_wrong3 : ¬Law ReducerGetAt (fun a => rd a "reducer") := no_lawG reducerGet_iff ["context.reduction"] 40 me1 w0 rS (by decide +kernel)
/-- Nothing is stored. -/
theorem reducerSet_wrong1 : ¬Law ReducerSetAt (fun _ => return .none) := no_lawG reducerSet_iff ["context.reduction"] 40 ((me1, .obj 3)) w0 rS (by decide +kernel)
/-- The value is given back. -/
theorem reducerSet_wrong2 : ¬Law ReducerSetAt (fun a => andV a.2 (reducerSet a)) := no_lawG reducerSet_iff ["context.reduction"] 40 ((me1, .obj 3)) w0 rS (by decide +kernel)
/-- None is stored. -/
theorem reducerSet_wrong3 : ¬Law ReducerSetAt (fun a => reducerSet (a.1, .none)) := no_lawG reducerSet_iff ["context.reduction"] 40 ((me1, .obj 3)) w0 rS (by decide +kernel)
/-- self is given. -/
theorem baseThere_wrong1 : ¬Law (NothingAt (α := V)) (fun a => return a) := refutedBy nothing_iff me1 w0
/-- True is given. -/
theorem baseThere_wrong2 : ¬Law (NothingAt (α := V)) (fun _ => return .bool true) := refutedBy nothing_iff me1 w0
/-- The check of the forkserver -/
theorem baseThere_wrong3 : ¬Law (NothingAt (α := V)) (fun _ => fail (builtinX "ValueError" [] (cs "forkserver start method not available"))) := refutedBy nothing_iff me1 w0
/-- The function of BaseProcess -/
theorem spawnFork_wrong1 : ¬Law (NothingAt (α := Bool)) (fun _ => fn "util._run_after_forkers") := refutedBy nothing_iff false (slW [] [("util._run_after_forkers", [o 5])])
/-- True is given. -/
theorem spawnFork_wrong2 : ¬Law (NothingAt (α := Bool)) (fun _ => return .bool true) := refutedBy nothing_iff false w0
/-- An error -/
theorem spawnFork_wrong3 : ¬Law (NothingAt (α := Bool)) (fun _ => fail (builtinX "NotImplementedError" ["RuntimeError"])) := refutedBy nothing_iff false w0
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx
