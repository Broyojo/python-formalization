import PyLean.TextLibs.Mp.Work

/-! Lib/multiprocessing/pool.py: a Pool is made, closed, joined and shown -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (neV NeV neV_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn (toIndex ToIndex toIndex_iff)

/-! ### _setup_queues (:345-349, :932-936), _check_running (:351-353), __reduce__ (:642-645) -/
/-- Two queues of the context, and the send of the one and the recv of the other -/
def setupQueues : M (V) := do
  let c ← ownA "self._ctx" "Pool"
  let q ← method "SimpleQueue" c []
  let _ ← keep [("self._inqueue", q)]
  let c ← ownA "self._ctx" "Pool"
  let q ← method "SimpleQueue" c []
  let _ ← keep [("self._outqueue", q)]
  let q ← ownA "self._inqueue" "Pool"
  let p ← method "._writer" q []
  let f ← method ".send" p []
  let _ ← keep [("self._quick_put", f)]
  let q ← ownA "self._outqueue" "Pool"
  let p ← method "._reader" q []
  let f ← method ".recv" p []
  let _ ← keep [("self._quick_get", f)]
  return V.none
def SetupQueuesAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self._ctx" "Pool" y fun c =>
  Got (Method "SimpleQueue" c [] [] w s) y fun q s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._inqueue", q)] s)) y fun _ s =>
  Own s "self._ctx" "Pool" y fun c =>
  Got (Method "SimpleQueue" c [] [] w s) y fun q s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._outqueue", q)] s)) y fun _ s =>
  Own s "self._inqueue" "Pool" y fun q =>
  Got (Method "._writer" q [] [] w s) y fun p s =>
  Got (Method ".send" p [] [] w s) y fun f s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._quick_put", f)] s)) y fun _ s =>
  Own s "self._outqueue" "Pool" y fun q =>
  Got (Method "._reader" q [] [] w s) y fun p s =>
  Got (Method ".recv" p [] [] w s) y fun f s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._quick_get", f)] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem setupQueues_iff {w s y} : SetupQueuesAt w s y ↔ y = setupQueues w s := by
  unfold SetupQueuesAt setupQueues; mq

/-- Two of queue.SimpleQueue, and the put of the one and the get of the other -/
def tpSetupQueues : M (V) := do
  let q ← call "queue.SimpleQueue" []
  let _ ← keep [("self._inqueue", q)]
  let q ← call "queue.SimpleQueue" []
  let _ ← keep [("self._outqueue", q)]
  let q ← ownA "self._inqueue" "ThreadPool"
  let f ← method ".put" q []
  let _ ← keep [("self._quick_put", f)]
  let q ← ownA "self._outqueue" "ThreadPool"
  let f ← method ".get" q []
  let _ ← keep [("self._quick_get", f)]
  return V.none
def TpSetupQueuesAt (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "queue.SimpleQueue" [] s) y fun q s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._inqueue", q)] s)) y fun _ s =>
  On (w.ask "queue.SimpleQueue" [] s) y fun q s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._outqueue", q)] s)) y fun _ s =>
  Own s "self._inqueue" "ThreadPool" y fun q =>
  Got (Method ".put" q [] [] w s) y fun f s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._quick_put", f)] s)) y fun _ s =>
  Own s "self._outqueue" "ThreadPool" y fun q =>
  Got (Method ".get" q [] [] w s) y fun f s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._quick_get", f)] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem tpSetupQueues_iff {w s y} : TpSetupQueuesAt w s y ↔ y = tpSetupQueues w s := by
  unfold TpSetupQueuesAt tpSetupQueues; mq

/-- Nothing for a pool that runs, and a ValueError for any other -/
def checkRunning : M (V) := do
  let st0 ← ownA "self._state" "Pool"
  let b ← neV st0 (st "RUN")
  ifV b (raise (builtinX "ValueError" [] (cs "Pool not running"))) (return V.none)
def CheckRunningAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self._state" "Pool" y fun st0 =>
  Got (NeV st0 (st "RUN") w s) y fun b s =>
  IfV b w s y (fun s => y = (.error (builtinX "ValueError" [] (cs "Pool not running")), s)) fun s => y = (.ok V.none, s)
theorem checkRunning_iff {w s y} : CheckRunningAt w s y ↔ y = checkRunning w s := by
  unfold CheckRunningAt checkRunning; mq

/-- The body is constant: a NotImplementedError, and nothing of self is looked at. -/
def poolReduce : M (V) := do
  raise (builtinX "NotImplementedError" ["RuntimeError"] (cs "pool objects cannot be passed between processes or pickled"))
def PoolReduceAt (w : World) (s : S) (y : R (V)) : Prop := y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "pool objects cannot be passed between processes or pickled")), s)
theorem poolReduce_iff {w s y} : PoolReduceAt w s y ↔ y = poolReduce w s := by
  unfold PoolReduceAt poolReduce; exact Iff.rfl

/-! ### Pool.__init__ (:183-262), ThreadPool.__init__ (:929-930) -/
/-- `self.a = threading.Thread(target=target, args=args)`, which is made a daemon, gets the state RUN and is started; self.a is read anew each time. -/
def launch (a : String) (target : String) (args : V) : M (V) := do
  let t ← call "threading.Thread" [] [(cs "target", cls target), (cs "args", args)]
  let _ ← keep [(a, t)]
  let t ← ownA a "Pool"
  let _ ← setTo t "daemon" (.bool true)
  let t ← ownA a "Pool"
  let _ ← setTo t "_state" (st "RUN")
  let t ← ownA a "Pool"
  let _ ← method "start" t []
  return V.none
def LaunchAt (a : String) (target : String) (args : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "threading.Thread" [] s [(cs "target", cls target), (cs "args", args)]) y fun t s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [(a, t)] s)) y fun _ s =>
  Own s a "Pool" y fun t =>
  Got (SetTo t "daemon" (.bool true) w s) y fun _ s =>
  Own s a "Pool" y fun t =>
  Got (SetTo t "_state" (st "RUN") w s) y fun _ s =>
  Own s a "Pool" y fun t =>
  Got (Method "start" t [] [] w s) y fun _ s =>
  y = (.ok V.none, s)
theorem launch_iff {a : String} {target : String} {args : V} {w s y} : LaunchAt a target args w s y ↔ y = launch a target args w s := by
  unfold LaunchAt launch; mq

/-- The number of the processes: the one that is given, or that of the processors, or 1 -/
def howMany (p : V) : M (V) := do
  if p = .none then (do let c ← call "os.process_cpu_count" []; ifV c (return c) (return (.int 1))) else (return p)
def HowManyAt (p : V) (w : World) (s : S) (y : R (V)) : Prop := (p = .none → On (w.ask "os.process_cpu_count" [] s) y fun c s =>
  IfV c w s y (fun s => y = (.ok c, s)) fun s => y = (.ok (.int 1), s)) ∧ (¬(p = .none) → y = (.ok p, s))
theorem howMany_iff {p : V} {w s y} : HowManyAt p w s y ↔ y = howMany p w s := by
  unfold HowManyAt howMany; mq

/-- The checks of __init__, behind the queues and the cache -/
def checkArgs (p : V) (m : V) (init : V) : M (V) := do
  let b ← cmpM .lt p (.int 1)
  ifV b (raise (builtinX "ValueError" [] (cs "Number of processes must be at least 1"))) (do let _ ← (if m = .none then (return V.none) else (do let i ← isInt m; let b ← (ifV i (cmpM .le m (.int 0)) (return (V.bool true))); ifV b (raise (builtinX "ValueError" [] (cs "maxtasksperchild must be a positive int or None"))) (return V.none))); if init = .none then (return V.none) else (do let c ← canCall init; ifV c (return V.none) (raise (typeX (cs "initializer must be a callable")))))
def CheckArgsAt (p : V) (m : V) (init : V) (w : World) (s : S) (y : R (V)) : Prop := Got (CmpAt .lt p (.int 1) w s) y fun b s =>
  IfV b w s y (fun s => y = (.error (builtinX "ValueError" [] (cs "Number of processes must be at least 1")), s)) fun s => Got (fun z0 => (m = .none → z0 = (.ok V.none, s)) ∧ (¬(m = .none) → Got (IsInt m w s) z0 fun i s =>
  Got (fun z1 => IfV i w s z1 (fun s => CmpAt .le m (.int 0) w s z1) fun s => z1 = (.ok (V.bool true), s)) z0 fun b s =>
  IfV b w s z0 (fun s => z0 = (.error (builtinX "ValueError" [] (cs "maxtasksperchild must be a positive int or None")), s)) fun s => z0 = (.ok V.none, s))) y fun _ s =>
  (init = .none → y = (.ok V.none, s)) ∧ (¬(init = .none) → Got (CanCall init w s) y fun c s =>
  IfV c w s y (fun s => y = (.ok V.none, s)) fun s => y = (.error (typeX (cs "initializer must be a callable")), s))
theorem checkArgs_iff {p : V} {m : V} {init : V} {w s y} : CheckArgsAt p m init w s y ↔ y = checkArgs p m init w s := by
  unfold CheckArgsAt checkArgs; mq

/-- `if p.exitcode is None: p.terminate()` while e is handled -/
def stopEach (e : X) (p : V) (a : V) : M (V) := do
  let c ← method ".exitcode" p [] (within e)
  if c = .none then (do let _ ← method "terminate" p [] (within e); return a) else (return a)
def StopEachAt (e : X) (p : V) (a : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method ".exitcode" p [] (within e) w s) y fun c s =>
  (c = .none → Got (Method "terminate" p [] (within e) w s) y fun _ s =>
  y = (.ok a, s)) ∧ (¬(c = .none) → y = (.ok a, s))
theorem stopEach_iff {e : X} {p : V} {a : V} {w s y} : StopEachAt e p a w s y ↔ y = stopEach e p a w s := by
  unfold StopEachAt stopEach; mq

/-- `p.join()`, while an exception with these words for the log is handled, or none -/
def joinEach (kw : List (T × V)) (p : V) (a : V) : M (V) := do
  let _ ← method "join" p [] kw
  return a
def JoinEachAt (kw : List (T × V)) (p : V) (a : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method "join" p [] kw w s) y fun _ s =>
  y = (.ok a, s)
theorem joinEach_iff {kw : List (T × V)} {p : V} {a : V} {w s y} : JoinEachAt kw p a w s y ↔ y = joinEach kw p a w s := by
  unfold JoinEachAt joinEach; mq

/-- The processes are started; after an Exception each one that runs is terminated, each one is joined, and the exception goes on. -/
def fillPool (n : Nat) : M (V) := do
  tryX (call "self._repopulate_pool" []) ["Exception"] fun e => (do let l ← ownA "self._pool" "Pool"; let _ ← forL l (stopEach e) n .none; let l ← ownA "self._pool" "Pool"; let _ ← forL l (joinEach (within e)) n .none; raise e)
def FillPoolAt (n : Nat) (w : World) (s : S) (y : R (V)) : Prop := Tried (fun z0 : R V => z0 = w.ask "self._repopulate_pool" [] s) ["Exception"] y (fun e s => Own s "self._pool" "Pool" y fun l =>
  Got (ForL l (fun x a s z => StopEachAt e x a w s z) n .none w s) y fun _ s =>
  Own s "self._pool" "Pool" y fun l =>
  Got (ForL l (fun x a s z => JoinEachAt (within e) x a w s z) n .none w s) y fun _ s =>
  y = (.error e, s)) fun v s => y = (.ok v, s)
theorem fillPool_iff {n : Nat} {w s y} : FillPoolAt n w s y ↔ y = fillPool n w s := by
  unfold FillPoolAt fillPool; mq

/-- The three threads and the finalizer, and then the state RUN -/
def poolStart : M (V) := do
  let k ← call "self._get_sentinels" []
  let l ← owns "Pool" ["self._cache", "self._taskqueue", "self._ctx", "self.Process", "self._processes", "self._pool", "self._inqueue", "self._outqueue", "self._initializer", "self._initargs", "self._maxtasksperchild", "self._wrap_exception"]
  let c ← ownA "self._change_notifier" "Pool"
  let _ ← launch "self._worker_handler" "Pool._handle_workers" (tup (l ++ [k, c]))
  let l ← owns "Pool" ["self._taskqueue", "self._quick_put", "self._outqueue", "self._pool", "self._cache"]
  let _ ← launch "self._task_handler" "Pool._handle_tasks" (tup l)
  let l ← owns "Pool" ["self._outqueue", "self._quick_get", "self._cache"]
  let _ ← launch "self._result_handler" "Pool._handle_results" (tup l)
  let l ← owns "Pool" ["self._taskqueue", "self._inqueue", "self._outqueue", "self._pool", "self._change_notifier", "self._worker_handler", "self._task_handler", "self._result_handler", "self._cache"]
  let f ← call "util.Finalize" [cls "self", cls "self._terminate_pool"] [(cs "args", tup l), (cs "exitpriority", .int 15)]
  let _ ← keep [("self._terminate", f), ("self._state", st "RUN")]
  return V.none
def PoolStartAt (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "self._get_sentinels" [] s) y fun k s =>
  Got (OwnsAt "Pool" ["self._cache", "self._taskqueue", "self._ctx", "self.Process", "self._processes", "self._pool", "self._inqueue", "self._outqueue", "self._initializer", "self._initargs", "self._maxtasksperchild", "self._wrap_exception"] w s) y fun l s =>
  Own s "self._change_notifier" "Pool" y fun c =>
  Got (LaunchAt "self._worker_handler" "Pool._handle_workers" (tup (l ++ [k, c])) w s) y fun _ s =>
  Got (OwnsAt "Pool" ["self._taskqueue", "self._quick_put", "self._outqueue", "self._pool", "self._cache"] w s) y fun l s =>
  Got (LaunchAt "self._task_handler" "Pool._handle_tasks" (tup l) w s) y fun _ s =>
  Got (OwnsAt "Pool" ["self._outqueue", "self._quick_get", "self._cache"] w s) y fun l s =>
  Got (LaunchAt "self._result_handler" "Pool._handle_results" (tup l) w s) y fun _ s =>
  Got (OwnsAt "Pool" ["self._taskqueue", "self._inqueue", "self._outqueue", "self._pool", "self._change_notifier", "self._worker_handler", "self._task_handler", "self._result_handler", "self._cache"] w s) y fun l s =>
  On (w.ask "util.Finalize" [cls "self", cls "self._terminate_pool"] s [(cs "args", tup l), (cs "exitpriority", .int 15)]) y fun f s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._terminate", f), ("self._state", st "RUN")] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem poolStart_iff {w s y} : PoolStartAt w s y ↔ y = poolStart w s := by
  unfold PoolStartAt poolStart; mq

/-- The attributes in their order, the queues, the cache, the checks, the processes and the threads; the list _pool is a new one. -/
def poolInit (n : Nat) (processes0 : O) (init0 : O) (initargs0 : O) (maxtasks0 : O) (ctx0 : O) : M (V) := do
  let processes := dflt processes0 V.none
  let init := dflt init0 V.none
  let initargs := dflt initargs0 (tup [])
  let maxtasks := dflt maxtasks0 V.none
  let ctx := dflt ctx0 V.none
  let l ← newList
  let _ ← keep [("self._pool", l), ("self._state", st "INIT")]
  let c ← (ifV ctx (return ctx) (call "get_context"))
  let _ ← keep [("self._ctx", c)]
  let _ ← call "self._setup_queues" []
  let q ← call "queue.SimpleQueue" []
  let _ ← keep [("self._taskqueue", q)]
  let c ← ownA "self._ctx" "Pool"
  let q ← method "SimpleQueue" c []
  let _ ← keep [("self._change_notifier", q)]
  let q ← ownA "self._change_notifier" "Pool"
  let d ← call "_PoolCache" [] [(cs "notifier", q)]
  let _ ← keep [("self._cache", d), ("self._maxtasksperchild", maxtasks), ("self._initializer", init), ("self._initargs", initargs)]
  let p ← howMany processes
  let _ ← checkArgs p maxtasks init
  let _ ← keep [("self._processes", p)]
  let _ ← fillPool n
  poolStart
def PoolInitAt (n : Nat) (processes0 : O) (init0 : O) (initargs0 : O) (maxtasks0 : O) (ctx0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ processes : V, Arg processes0 V.none processes → ∀ init : V, Arg init0 V.none init → ∀ initargs : V, Arg initargs0 (tup []) initargs → ∀ maxtasks : V, Arg maxtasks0 V.none maxtasks → ∀ ctx : V, Arg ctx0 V.none ctx → Got (NewList w s) y fun l s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._pool", l), ("self._state", st "INIT")] s)) y fun _ s =>
  Got (fun z0 => IfV ctx w s z0 (fun s => z0 = (.ok ctx, s)) fun s => z0 = w.ask "get_context" [] s) y fun c s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._ctx", c)] s)) y fun _ s =>
  On (w.ask "self._setup_queues" [] s) y fun _ s =>
  On (w.ask "queue.SimpleQueue" [] s) y fun q s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._taskqueue", q)] s)) y fun _ s =>
  Own s "self._ctx" "Pool" y fun c =>
  Got (Method "SimpleQueue" c [] [] w s) y fun q s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._change_notifier", q)] s)) y fun _ s =>
  Own s "self._change_notifier" "Pool" y fun q =>
  On (w.ask "_PoolCache" [] s [(cs "notifier", q)]) y fun d s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._cache", d), ("self._maxtasksperchild", maxtasks), ("self._initializer", init), ("self._initargs", initargs)] s)) y fun _ s =>
  Got (HowManyAt processes w s) y fun p s =>
  Got (CheckArgsAt p maxtasks init w s) y fun _ s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._processes", p)] s)) y fun _ s =>
  Got (FillPoolAt n w s) y fun _ s =>
  PoolStartAt w s y
theorem poolInit_iff {n : Nat} {processes0 : O} {init0 : O} {initargs0 : O} {maxtasks0 : O} {ctx0 : O} {w s y} : PoolInitAt n processes0 init0 initargs0 maxtasks0 ctx0 w s y ↔ y = poolInit n processes0 init0 initargs0 maxtasks0 ctx0 w s := by
  unfold PoolInitAt poolInit; simp only [arg_all]; mq

theorem poolInit_settled (a b c d e : O) : Settled fun n => poolInit n a b c d e := settled fun n => by
  unfold poolInit fillPool
  more
/-- Pool.__init__ with these three, and with what it takes for the other two when they are left out -/
def tpInit (processes0 : O) (init0 : O) (initargs0 : O) : M (V) := do
  let processes := dflt processes0 V.none
  let init := dflt init0 V.none
  let initargs := dflt initargs0 (tup [])
  let _ ← call "Pool.__init__" [cls "self", processes, init, initargs]
  return V.none
def TpInitAt (processes0 : O) (init0 : O) (initargs0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ processes : V, Arg processes0 V.none processes → ∀ init : V, Arg init0 V.none init → ∀ initargs : V, Arg initargs0 (tup []) initargs → On (w.ask "Pool.__init__" [cls "self", processes, init, initargs] s) y fun _ s =>
  y = (.ok V.none, s)
theorem tpInit_iff {processes0 : O} {init0 : O} {initargs0 : O} {w s y} : TpInitAt processes0 init0 initargs0 w s y ↔ y = tpInit processes0 init0 initargs0 w s := by
  unfold TpInitAt tpInit; simp only [arg_all]; mq

/-! ### __del__ (:266-271), __repr__ (:273-277) -/
/-- A pool that was not closed is told by a ResourceWarning, and the thread for the workers is woken. -/
def poolDel (warn0 : O) (run0 : O) : M (V) := do
  let warn := dflt warn0 (cls "warnings.warn")
  let run := dflt run0 (st "RUN")
  let st0 ← ownA "self._state" "Pool"
  let b ← eqV st0 run
  ifV b (do let t ← call "repr" [cls "self"]; let t ← strN t; let _ ← callK warn [.str (cs "unclosed running multiprocessing pool " ++ t), cls "ResourceWarning"] [(cs "source", cls "self")]; let c ← orNone "self._change_notifier"; if c = .none then (return V.none) else (do let q ← ownA "self._change_notifier" "Pool"; let _ ← method "put" q [.none]; return V.none)) (return V.none)
def PoolDelAt (warn0 : O) (run0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ warn : V, Arg warn0 (cls "warnings.warn") warn → ∀ run : V, Arg run0 (st "RUN") run → Own s "self._state" "Pool" y fun st0 =>
  Got (Wb.EqV st0 run w s) y fun b s =>
  IfV b w s y (fun s => On (w.ask "repr" [cls "self"] s) y fun t s =>
  StrN t w s y fun t s =>
  Got (CallK warn [.str (cs "unclosed running multiprocessing pool " ++ t), cls "ResourceWarning"] [(cs "source", cls "self")] w s) y fun _ s =>
  Got (OrNone "self._change_notifier" w s) y fun c s =>
  (c = .none → y = (.ok V.none, s)) ∧ (¬(c = .none) → Own s "self._change_notifier" "Pool" y fun q =>
  Got (Method "put" q [.none] [] w s) y fun _ s =>
  y = (.ok V.none, s))) fun s => y = (.ok V.none, s)
theorem poolDel_iff {warn0 : O} {run0 : O} {w s y} : PoolDelAt warn0 run0 w s y ↔ y = poolDel warn0 run0 w s := by
  unfold PoolDelAt poolDel; simp only [arg_all]; mq

/-- The module and the name of the class, the state, and the number of the processes -/
def poolRepr : M (V) := do
  let m ← glob "self.__class__.__module__"
  let c ← glob "self.__class__.__qualname__"
  let m ← fmt m
  let c ← fmt c
  let st0 ← ownA "self._state" "Pool"
  let st1 ← fmt st0
  let l ← ownA "self._pool" "Pool"
  let k ← sizeOf' l
  let k ← fmt k
  return (.str (cs "<" ++ (m ++ (cs "." ++ (c ++ (cs " state=" ++ (st1 ++ (cs " pool_size=" ++ (k ++ cs ">")))))))))
def PoolReprAt (w : World) (s : S) (y : R (V)) : Prop := Glob s "self.__class__.__module__" y fun m =>
  Glob s "self.__class__.__qualname__" y fun c =>
  Fmt m w s y fun m s =>
  Fmt c w s y fun c s =>
  Own s "self._state" "Pool" y fun st0 =>
  Fmt st0 w s y fun st1 s =>
  Own s "self._pool" "Pool" y fun l =>
  Got (SizeOf' l w s) y fun k s =>
  Fmt k w s y fun k s =>
  y = (.ok (.str (cs "<" ++ (m ++ (cs "." ++ (c ++ (cs " state=" ++ (st1 ++ (cs " pool_size=" ++ (k ++ cs ">"))))))))), s)
theorem poolRepr_iff {w s y} : PoolReprAt w s y ↔ y = poolRepr w s := by
  unfold PoolReprAt poolRepr; mq

/-! ### close (:647-652), terminate (:654-657), join (:659-669), __enter__ (:734-736), __exit__ (:738-739) -/
/-- A pool that runs becomes CLOSE, and so does the thread for its workers, which is woken; for any other pool nothing is done. -/
def poolClose : M (V) := do
  let _ ← call "util.debug" [st "closing pool"]
  let st0 ← ownA "self._state" "Pool"
  let b ← eqV st0 (st "RUN")
  ifV b (do let _ ← keep [("self._state", st "CLOSE")]; let h ← ownA "self._worker_handler" "Pool"; let _ ← setTo h "_state" (st "CLOSE"); let q ← ownA "self._change_notifier" "Pool"; let _ ← method "put" q [.none]; return V.none) (return V.none)
def PoolCloseAt (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "util.debug" [st "closing pool"] s) y fun _ s =>
  Own s "self._state" "Pool" y fun st0 =>
  Got (Wb.EqV st0 (st "RUN") w s) y fun b s =>
  IfV b w s y (fun s => Got (fun z0 : R V => z0 = (.ok .none, told [("self._state", st "CLOSE")] s)) y fun _ s =>
  Own s "self._worker_handler" "Pool" y fun h =>
  Got (SetTo h "_state" (st "CLOSE") w s) y fun _ s =>
  Own s "self._change_notifier" "Pool" y fun q =>
  Got (Method "put" q [.none] [] w s) y fun _ s =>
  y = (.ok V.none, s)) fun s => y = (.ok V.none, s)
theorem poolClose_iff {w s y} : PoolCloseAt w s y ↔ y = poolClose w s := by
  unfold PoolCloseAt poolClose; mq

/-- The state, and then the finalizer -/
def poolTerminate : M (V) := do
  let _ ← call "util.debug" [st "terminating pool"]
  let _ ← keep [("self._state", st "TERMINATE")]
  let f ← ownA "self._terminate" "Pool"
  let _ ← applyV f []
  return V.none
def PoolTerminateAt (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "util.debug" [st "terminating pool"] s) y fun _ s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self._state", st "TERMINATE")] s)) y fun _ s =>
  Own s "self._terminate" "Pool" y fun f =>
  Got (ApplyAt f [] w s) y fun _ s =>
  y = (.ok V.none, s)
theorem poolTerminate_iff {w s y} : PoolTerminateAt w s y ↔ y = poolTerminate w s := by
  unfold PoolTerminateAt poolTerminate; mq

/-- Only behind close or terminate: the three threads, and then each process -/
def poolJoin (n : Nat) : M (V) := do
  let _ ← call "util.debug" [st "joining pool"]
  let st0 ← ownA "self._state" "Pool"
  let b ← eqV st0 (st "RUN")
  ifV b (raise (builtinX "ValueError" [] (cs "Pool is still running"))) (do let st0 ← ownA "self._state" "Pool"; let b ← eqV (st "CLOSE") st0; let b ← (ifV b (return (V.bool true)) (do let b ← eqV (st "TERMINATE") st0; ifV b (return (V.bool true)) (return (V.bool false)))); if b = .bool true then (do let h ← ownA "self._worker_handler" "Pool"; let _ ← method "join" h []; let h ← ownA "self._task_handler" "Pool"; let _ ← method "join" h []; let h ← ownA "self._result_handler" "Pool"; let _ ← method "join" h []; let l ← ownA "self._pool" "Pool"; let _ ← forL l (joinEach []) n .none; return V.none) else (raise (builtinX "ValueError" [] (cs "In unknown state"))))
def PoolJoinAt (n : Nat) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "util.debug" [st "joining pool"] s) y fun _ s =>
  Own s "self._state" "Pool" y fun st0 =>
  Got (Wb.EqV st0 (st "RUN") w s) y fun b s =>
  IfV b w s y (fun s => y = (.error (builtinX "ValueError" [] (cs "Pool is still running")), s)) fun s => Own s "self._state" "Pool" y fun st0 =>
  Got (Wb.EqV (st "CLOSE") st0 w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => z0 = (.ok (V.bool true), s)) fun s => Got (Wb.EqV (st "TERMINATE") st0 w s) z0 fun b s =>
  IfV b w s z0 (fun s => z0 = (.ok (V.bool true), s)) fun s => z0 = (.ok (V.bool false), s)) y fun b s =>
  (b = .bool true → Own s "self._worker_handler" "Pool" y fun h =>
  Got (Method "join" h [] [] w s) y fun _ s =>
  Own s "self._task_handler" "Pool" y fun h =>
  Got (Method "join" h [] [] w s) y fun _ s =>
  Own s "self._result_handler" "Pool" y fun h =>
  Got (Method "join" h [] [] w s) y fun _ s =>
  Own s "self._pool" "Pool" y fun l =>
  Got (ForL l (fun x a s z => JoinEachAt [] x a w s z) n .none w s) y fun _ s =>
  y = (.ok V.none, s)) ∧ (¬(b = .bool true) → y = (.error (builtinX "ValueError" [] (cs "In unknown state")), s))
theorem poolJoin_iff {n : Nat} {w s y} : PoolJoinAt n w s y ↔ y = poolJoin n w s := by
  unfold PoolJoinAt poolJoin; mq

theorem poolJoin_settled : Settled fun n => poolJoin n := settled fun n => by
  unfold poolJoin
  more
/-- self, when it runs -/
def poolEnter : M (V) := do
  let _ ← call "self._check_running" []
  return (cls "self")
def PoolEnterAt (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "self._check_running" [] s) y fun _ s =>
  y = (.ok (cls "self"), s)
theorem poolEnter_iff {w s y} : PoolEnterAt w s y ↔ y = poolEnter w s := by
  unfold PoolEnterAt poolEnter; mq

/-- terminate(), whatever the exception is; the answer None lets it go on. -/
def poolExit (a : V) (b : V) (c : V) : M (V) := do
  let _ ← call "self.terminate" []
  return V.none
def PoolExitAt (a : V) (b : V) (c : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "self.terminate" [] s) y fun _ s =>
  y = (.ok V.none, s)
theorem poolExit_iff {a : V} {b : V} {c : V} {w s y} : PoolExitAt a b c w s y ↔ y = poolExit a b c w s := by
  unfold PoolExitAt poolExit; mq

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
