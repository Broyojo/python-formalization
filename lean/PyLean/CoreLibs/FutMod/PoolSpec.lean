import PyLean.CoreLibs.FutMod.Pool

/-! Lib/concurrent/futures/thread.py: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `_python_exit`: With `_global_shutdown_lock` held `_shutdown` becomes True. Then `list(_threads_queues.items())`; `q.put(None)` for each pair of it, and only after all of these `t.join()` for each. -/
def PythonExitIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let k := fun (u : Unit) (s : U) => (
    after items := W.call "_threads_queues.items()" [];
    after items2 := W.call "list(_)" [items];
    Over W h n items2 () (fun (u2 : Unit) item s k =>
      after pr := W.pair item;
      then! W.call "_.put(_)" [pr.2, W.none];
      gives ()) s fun u3 s =>
    Over W h n items2 () (fun (u4 : Unit) item2 s k =>
      after pr2 := W.pair item2;
      then! W.call "_.join()" [pr2.1];
      gives ()) s fun u5 s =>
    gives W.none : Prop)
  WithE W h (W.glob "_global_shutdown_lock") s k fun _ s k h =>
  then! W.call "_shutdown = _" [(W.bool true)];
  gives ()
theorem pythonExit_only (n : Nat) : Only (fun a s R => PythonExitIs W n a s (Ret R) (Err R)) (pythonExit W n) := by same_p pythonExit PythonExitIs []
/-- `WorkerContext.prepare`: If `initializer` is not None and not callable: TypeError(`initializer must be a callable`). Else two functions, as a pair: `create_context`, which keeps the class, the initializer and its arguments, and `resolve_task`. -/
def WorkerContextPrepareIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let cls := a.1
  let initializer := a.2.1
  let initargs := a.2.2
  let k := fun (u : Unit) (s : U) => (
    gives (W.tup [(W.clo "create_context" [cls, initializer, initargs]), (W.clo "resolve_task" [])]) : Prop)
  if W.isNone initializer = false then
    after callable := W.call "callable(_)" [initializer];
    after b := W.truth callable;
    if b = false then
      h (W.exc "TypeError" [(W.s "initializer must be a callable")]) s
    else
      gives ()
  else
    gives ()
theorem workerContextPrepare_only : Only (fun a s R => WorkerContextPrepareIs W a s (Ret R) (Err R)) (workerContextPrepare W) := by same_p workerContextPrepare WorkerContextPrepareIs []
/-- `WorkerContext.prepare.create_context`: the first function that `prepare` gives: gives a new `cls(initializer, initargs)`. -/
def WorkerContextPrepareCreateContextIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let cls := a.1
  let initializer := a.2.1
  let initargs := a.2.2
  after val := W.call "_(_, _)" [cls, initializer, initargs];
  gives val
theorem workerContextPrepareCreateContext_only : Only (fun a s R => WorkerContextPrepareCreateContextIs W a s (Ret R) (Err R)) (workerContextPrepareCreateContext W) := by same_p workerContextPrepareCreateContext WorkerContextPrepareCreateContextIs []
/-- `WorkerContext.prepare.resolve_task`: the second one: gives the tuple `(fn, args, kwargs)` of its arguments; its body is constant. -/
def WorkerContextPrepareResolveTaskIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fn := a.1
  let args := a.2.1
  let kwargs := a.2.2
  gives (W.tup [fn, args, kwargs])
theorem workerContextPrepareResolveTask_only : Only (fun a s R => WorkerContextPrepareResolveTaskIs W a s (Ret R) (Err R)) (workerContextPrepareResolveTask W) := by same_p workerContextPrepareResolveTask WorkerContextPrepareResolveTaskIs []
/-- `WorkerContext.__init__`: `initializer` and `initargs` are the arguments, set in this order. -/
def WorkerContextInitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let initializer := a.2.1
  let initargs := a.2.2
  put "initializer" self initializer;
  put "initargs" self initargs;
  gives W.none
theorem workerContextInit_only : Only (fun a s R => WorkerContextInitIs W a s (Ret R) (Err R)) (workerContextInit W) := by same_p workerContextInit WorkerContextInitIs []
/-- `WorkerContext.initialize`: `self.initializer(*self.initargs)` if `initializer` is not None; None is given. -/
def WorkerContextInitializeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initializer := W.attr "initializer" self;
  if W.isNone initializer = false then
    after initargs := W.attr "initargs" self;
    then! W.call "_.initializer(*_)" [self, initargs];
    gives W.none
  else
    gives W.none
theorem workerContextInitialize_only : Only (fun a s R => WorkerContextInitializeIs W a s (Ret R) (Err R)) (workerContextInitialize W) := by same_p workerContextInitialize WorkerContextInitializeIs []
/-- `WorkerContext.finalize`: None; nothing is called and nothing changes; the body is constant. -/
def WorkerContextFinalizeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem workerContextFinalize_only : Only (fun a s R => WorkerContextFinalizeIs W a s (Ret R) (Err R)) (workerContextFinalize W) := by same_p workerContextFinalize WorkerContextFinalizeIs []
/-- `WorkerContext.run`: `task` is taken apart into three, `fn`, `args` and `kwargs`, and what `fn(*args, **kwargs)` gives is given. A task of another length is a ValueError. -/
def WorkerContextRunIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let task := a.2
  after tr := W.triple task;
  after val := W.call "_(*_, **_)" [tr.1, tr.2.1, tr.2.2];
  gives val
theorem workerContextRun_only : Only (fun a s R => WorkerContextRunIs W a s (Ret R) (Err R)) (workerContextRun W) := by same_p workerContextRun WorkerContextRunIs []
/-- `_WorkItem.__init__`: `future` and `task` are the arguments, set in this order. -/
def WorkItemInitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2.1
  let task := a.2.2
  put "future" self future;
  put "task" self task;
  gives W.none
theorem workItemInit_only : Only (fun a s R => WorkItemInitIs W a s (Ret R) (Err R)) (workItemInit W) := by same_p workItemInit WorkItemInitIs []
/-- `_WorkItem.run`: If `future.set_running_or_notify_cancel()` is false nothing more is done. Else `ctx.run(task)`: any exception of it, also KeyboardInterrupt and SystemExit, goes to `future.set_exception` and not out; a result goes to `future.set_result`, and an exception of `set_result` goes out. None is given. -/
def WorkItemRunIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let ctx := a.2
  after future := W.attr "future" self;
  after set_running_or_notify_cancel := W.call "_.set_running_or_notify_cancel()" [future];
  after b := W.truth set_running_or_notify_cancel;
  if b = false then
    gives W.none
  else
    let k := fun (fine : Bool × O) (s : U) => (
      if fine.1 = true then
        after future3 := W.attr "future" self;
        then! W.call "_.set_result(_)" [future3, fine.2];
        gives W.none
      else
        gives W.none : Prop)
    let h := fun (exc : O) (s : U) => (
      after future2 := W.attr "future" self;
      then! W.call "_.set_exception(_)" [future2, exc];
      gives (false, W.none) : Prop)
    after task := W.attr "task" self;
    after result := W.call "_.run(_)" [ctx, task];
    gives (true, result)
theorem workItemRun_only : Only (fun a s R => WorkItemRunIs W a s (Ret R) (Err R)) (workItemRun W) := by same_p workItemRun WorkItemRunIs []
/-- `_worker`: `ctx.initialize()`: after any exception of it `LOGGER.critical('Exception in initializer:', exc_info=True)`, then `_initializer_failed()` of what `executor_reference()` gives if that is not None, and the function returns; `ctx.finalize()` is not called then. Else, again and again: `work_queue.get_nowait()`, or, after queue.Empty, `_idle_semaphore.release()` of the executor if it still is there, and `work_queue.get(block=True)`. An item that is not None is run with `ctx`. After a None: if `_shutdown` of the module is true, or the executor is gone, or its `_shutdown` is true, then `_shutdown` of the executor is True if it is not gone, None is put into the queue for the next thread, and the loop ends. Any other exception in the loop, also of `work_item.run`, ends it with `LOGGER.critical('Exception in worker', exc_info=True)`. `ctx.finalize()` is called after the loop in each case, and None is given. -/
def WorkerRunIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let executor_reference := a.1
  let ctx := a.2.1
  let work_queue := a.2.2
  let k := fun (left : Bool × O × O) (s : U) => (
    if left.1 = true then
      gives left.2.1
    else
      let k0 := k
      let h0 := h
      let k := fun (v0 : O) (s : U) => (
        then! W.call "_.finalize()" [ctx];
        k0 v0 s : Prop)
      let h := fun (e0 : O) (s : U) => (
        then! W.call "_.finalize()" [ctx];
        h0 e0 s : Prop)
      let h := fun (exc2 : O) (s : U) => (
        then! W.call "_base.LOGGER.critical(_, exc_info=_)" [(W.s "Exception in worker"), (W.bool true)];
        gives W.none : Prop)
      While W h (fun (executor2 : O) s k =>
        if true = true then
          let k := fun (st : O × O) (s : U) => (
            if W.isNone st.2 = false then
              then! W.call "_.run(_)" [st.2, ctx];
              gives (.inl st.1)
            else
              after executor4 := W.call "_()" [executor_reference];
              let k := fun (b : Bool) (s : U) => (
                if b = true then
                  let k := fun (u3 : Unit) (s : U) => (
                    then! W.call "_.put(_)" [work_queue, W.none];
                    gives (.inr executor4) : Prop)
                  if W.isNone executor4 = false then
                    put "_shutdown" executor4 (W.bool true);
                    gives ()
                  else
                    gives ()
                else
                  gives (.inl executor4) : Prop)
              after shutdown := W.call "_shutdown" [];
              after b2 := W.truth shutdown;
              if b2 = false then
                if W.isNone executor4 = false then
                  after shutdown2 := W.attr "_shutdown" executor4;
                  after b3 := W.truth shutdown2;
                  gives b3
                else
                  gives true
              else
                gives true : Prop)
          let h := fun (exc3 : O) (s : U) => (
            if W.isExc "queue.Empty" exc3 = true then
              after executor3 := W.call "_()" [executor_reference];
              let k := fun (u2 : Unit) (s : U) => (
                after work_item := W.call "_.get(block=_)" [work_queue, (W.bool true)];
                gives (executor3, work_item) : Prop)
              if W.isNone executor3 = false then
                after idle_semaphore := W.attr "_idle_semaphore" executor3;
                then! W.call "_.release()" [idle_semaphore];
                gives ()
              else
                gives ()
            else
              h exc3 s : Prop)
          after work_item2 := W.call "_.get_nowait()" [work_queue];
          gives (executor2, work_item2)
        else
          gives (.inr executor2)) n left.2.2 s fun executor5 s =>
      gives W.none : Prop)
  let h := fun (exc : O) (s : U) => (
    then! W.call "_base.LOGGER.critical(_, exc_info=_)" [(W.s "Exception in initializer:"), (W.bool true)];
    after executor := W.call "_()" [executor_reference];
    let k := fun (u : Unit) (s : U) => (
      gives (true, W.none, executor) : Prop)
    if W.isNone executor = false then
      then! W.call "_._initializer_failed()" [executor];
      gives ()
    else
      gives () : Prop)
  then! W.call "_.initialize()" [ctx];
  gives (false, W.none, W.none)
theorem workerRun_only (n : Nat) : Only (fun a s R => WorkerRunIs W n a s (Ret R) (Err R)) (workerRun W n) := by same_p workerRun WorkerRunIs []
/-- `ThreadPoolExecutor.prepare_context`: Gives what `WorkerContext.prepare(initializer, initargs)` gives; the class is not looked at. -/
def PoolPrepareContextIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let cls := a.1
  let initializer := a.2.1
  let initargs := a.2.2
  after prepare := W.call "WorkerContext.prepare(_, _)" [initializer, initargs];
  gives prepare
theorem poolPrepareContext_only : Only (fun a s R => PoolPrepareContextIs W a s (Ret R) (Err R)) (poolPrepareContext W) := by same_p poolPrepareContext PoolPrepareContextIs []
/-- `ThreadPoolExecutor.__init__`: `max_workers` is `min(32, (os.process_cpu_count() or 1) + 4)` if it is None or left out; if it is `<= 0`: ValueError(`max_workers must be greater than 0`), before anything is set. `type(self).prepare_context(initializer, initargs, **ctxkwargs)` is taken apart into `_create_worker_context` and `_resolve_work_item_task`; then `_max_workers`, a new `queue.SimpleQueue()`, `threading.Semaphore(0)`, `set()`, `_broken` and `_shutdown` as False, a new `threading.Lock()`, and `_thread_name_prefix`, which is `ThreadPoolExecutor-N` with N of `_counter()` if the argument is false. -/
def PoolInitIs (a : O × Option O × Option O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let max_workers := a.2.1.getD W.none
  let thread_name_prefix := a.2.2.1.getD (W.s "")
  let initializer := a.2.2.2.1.getD W.none
  let initargs := a.2.2.2.2.1.getD (W.tup [])
  let ctxkwargs := a.2.2.2.2.2.getD W.none
  let k := fun (max_workers2 : O) (s : U) => (
    after b2 := W.test "_ <= _" [max_workers2, (W.int 0)];
    if b2 = true then
      h (W.exc "ValueError" [(W.s "max_workers must be greater than 0")]) s
    else
      after type := W.call "type(_)" [self];
      after prepare_context := W.call "_.prepare_context(_, _, **_)" [type, initializer, initargs, ctxkwargs];
      after pr := W.pair prepare_context;
      put "_create_worker_context" self pr.1;
      put "_resolve_work_item_task" self pr.2;
      put "_max_workers" self max_workers2;
      after SimpleQueue := W.call "queue.SimpleQueue()" [];
      put "_work_queue" self SimpleQueue;
      after Semaphore := W.call "threading.Semaphore(_)" [(W.int 0)];
      put "_idle_semaphore" self Semaphore;
      after set := W.call "set()" [];
      put "_threads" self set;
      put "_broken" self (W.bool false);
      put "_shutdown" self (W.bool false);
      after Lock := W.call "threading.Lock()" [];
      put "_shutdown_lock" self Lock;
      after b3 := W.truth thread_name_prefix;
      let k := fun (val3 : O) (s : U) => (
        put "_thread_name_prefix" self val3;
        gives W.none : Prop)
      if b3 = true then
        gives thread_name_prefix
      else
        after counter := W.call "_._counter()" [self];
        after txt := W.text counter;
        gives (W.str (cs "ThreadPoolExecutor-" ++ txt)) : Prop)
  if W.isNone max_workers = true then
    after process_cpu_count := W.call "os.process_cpu_count()" [];
    after b := W.truth process_cpu_count;
    let k := fun (val : O) (s : U) => (
      after val2 := W.call "_ + _" [val, (W.int 4)];
      after max_workers3 := W.call "min(_, _)" [(W.int 32), val2];
      gives max_workers3 : Prop)
    if b = true then
      gives process_cpu_count
    else
      gives (W.int 1)
  else
    gives max_workers
theorem poolInit_only : Only (fun a s R => PoolInitIs W a s (Ret R) (Err R)) (poolInit W) := by same_p poolInit PoolInitIs []
/-- `ThreadPoolExecutor.submit`: With `_shutdown_lock` and then `_global_shutdown_lock` held: raises `self.BROKEN(self._broken)` if `_broken` is true; RuntimeError(`cannot schedule new futures after shutdown`) if `_shutdown` is true; RuntimeError(`cannot schedule new futures after interpreter shutdown`) if `_shutdown` of the module is. Else a new `Future()`, the task of `_resolve_work_item_task(fn, args, kwargs)`, a `_WorkItem` of the two is put into the queue, `_adjust_thread_count()` is called, and the future is given. If `_adjust_thread_count` raises, the item stays in the queue and the caller has no future. -/
def PoolSubmitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let fn := a.2.1
  let args := a.2.2.1
  let kwargs := a.2.2.2
  after shutdown_lock := W.attr "_shutdown_lock" self;
  WithE W h shutdown_lock s k fun _ s k h =>
  WithE W h (W.glob "_global_shutdown_lock") s k fun _ s k h =>
  after broken := W.attr "_broken" self;
  after b := W.truth broken;
  if b = true then
    after broken2 := W.attr "_broken" self;
    after BROKEN := W.call "_.BROKEN(_)" [self, broken2];
    if W.isExc "BaseException" BROKEN = true then
      h BROKEN s
    else
      h (W.exc "TypeError" [W.s "exceptions must derive from BaseException"]) s
  else
    after shutdown := W.attr "_shutdown" self;
    after b2 := W.truth shutdown;
    if b2 = true then
      h (W.exc "RuntimeError" [(W.s "cannot schedule new futures after shutdown")]) s
    else
      after shutdown2 := W.call "_shutdown" [];
      after b3 := W.truth shutdown2;
      if b3 = true then
        h (W.exc "RuntimeError" [(W.s "cannot schedule new futures after interpreter shutdown")]) s
      else
        after f := W.call "_base.Future()" [];
        after task := W.call "_._resolve_work_item_task(_, _, _)" [self, fn, args, kwargs];
        after w := W.call "_WorkItem(_, _)" [f, task];
        after work_queue := W.attr "_work_queue" self;
        then! W.call "_.put(_)" [work_queue, w];
        then! W.call "_._adjust_thread_count()" [self];
        gives f
theorem poolSubmit_only : Only (fun a s R => PoolSubmitIs W a s (Ret R) (Err R)) (poolSubmit W) := by same_p poolSubmit PoolSubmitIs []
/-- What the part `poolAdjustThreadCountP1` of the function below does: `k` gets its value and `h` its exception. -/
def PoolAdjustThreadCountP1Is (W : World U O) (h : O → U → Prop) (b3 : Bool) (thread_name_prefix : O) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  if b3 = true then
    gives thread_name_prefix
  else
    gives self
theorem poolAdjustThreadCountP1_is {h : O → U → Prop} {b3 : Bool} {thread_name_prefix : O} {self : O} {s : U} {k : O → U → Prop} : Tries (poolAdjustThreadCountP1 W b3 thread_name_prefix self s) k h ↔ PoolAdjustThreadCountP1Is W h b3 thread_name_prefix self s k := by part_p poolAdjustThreadCountP1 PoolAdjustThreadCountP1Is []
/-- What the part `poolAdjustThreadCountP2` of the function below does: `k` gets its value and `h` its exception. -/
def PoolAdjustThreadCountP2Is (h : O → U → Prop) (self : O) (typ : O) (s : U) (k : O → U → Prop) : Prop :=
  after work_queue2 := W.attr "_work_queue" self;
  then! W.call "_[_] = _" [(W.glob "_threads_queues"), typ, work_queue2];
  gives W.none
theorem poolAdjustThreadCountP2_is {h : O → U → Prop} {self : O} {typ : O} {s : U} {k : O → U → Prop} : Tries (poolAdjustThreadCountP2 W self typ s) k h ↔ PoolAdjustThreadCountP2Is W h self typ s k := by part_p poolAdjustThreadCountP2 PoolAdjustThreadCountP2Is [poolAdjustThreadCountP1_is]
/-- What the part `poolAdjustThreadCountP3` of the function below does: `k` gets its value and `h` its exception. -/
def PoolAdjustThreadCountP3Is (h : O → U → Prop) (self : O) (txt : T) (txt2 : T) (ref : O) (create_worker_context : O) (s : U) (k : O → U → Prop) : Prop :=
  after work_queue := W.attr "_work_queue" self;
  after typ := W.call "threading.Thread(name=_, target=_, args=_)" [(W.str (txt ++ cs "_" ++ txt2)), (W.glob "_worker"), (W.tup [ref, create_worker_context, work_queue])];
  then! W.call "_.start()" [typ];
  after threads2 := W.attr "_threads" self;
  then! W.call "_.add(_)" [threads2, typ];
  PoolAdjustThreadCountP2Is W h self typ s k
theorem poolAdjustThreadCountP3_is {h : O → U → Prop} {self : O} {txt : T} {txt2 : T} {ref : O} {create_worker_context : O} {s : U} {k : O → U → Prop} : Tries (poolAdjustThreadCountP3 W self txt txt2 ref create_worker_context s) k h ↔ PoolAdjustThreadCountP3Is W h self txt txt2 ref create_worker_context s k := by part_p poolAdjustThreadCountP3 PoolAdjustThreadCountP3Is [poolAdjustThreadCountP1_is, poolAdjustThreadCountP2_is]
/-- What the part `poolAdjustThreadCountP4` of the function below does: `k` gets its value and `h` its exception. -/
def PoolAdjustThreadCountP4Is (h : O → U → Prop) (b3 : Bool) (thread_name_prefix : O) (self : O) (len : Int) (q : O) (s : U) (k : O → U → Prop) : Prop :=
  PoolAdjustThreadCountP1Is W h b3 thread_name_prefix self s fun val s =>
  after txt := W.text val;
  after txt2 := W.text (W.int len);
  after ref := W.call "weakref.ref(_, _)" [self, (W.clo "weakref_cb" [q])];
  after create_worker_context := W.call "_._create_worker_context()" [self];
  PoolAdjustThreadCountP3Is W h self txt txt2 ref create_worker_context s k
theorem poolAdjustThreadCountP4_is {h : O → U → Prop} {b3 : Bool} {thread_name_prefix : O} {self : O} {len : Int} {q : O} {s : U} {k : O → U → Prop} : Tries (poolAdjustThreadCountP4 W b3 thread_name_prefix self len q s) k h ↔ PoolAdjustThreadCountP4Is W h b3 thread_name_prefix self len q s k := by part_p poolAdjustThreadCountP4 PoolAdjustThreadCountP4Is [poolAdjustThreadCountP1_is, poolAdjustThreadCountP2_is, poolAdjustThreadCountP3_is]
/-- What the part `poolAdjustThreadCountP5` of the function below does: `k` gets its value and `h` its exception. -/
def PoolAdjustThreadCountP5Is (h : O → U → Prop) (threads : O) (self : O) (q : O) (s : U) (k : O → U → Prop) : Prop :=
  after len := W.num "len(_)" [threads];
  after max_workers := W.attr "_max_workers" self;
  after b2 := W.test "_ < _" [(W.int len), max_workers];
  if b2 = true then
    after thread_name_prefix := W.attr "_thread_name_prefix" self;
    after b3 := W.truth thread_name_prefix;
    PoolAdjustThreadCountP4Is W h b3 thread_name_prefix self len q s k
  else
    gives W.none
theorem poolAdjustThreadCountP5_is {h : O → U → Prop} {threads : O} {self : O} {q : O} {s : U} {k : O → U → Prop} : Tries (poolAdjustThreadCountP5 W threads self q s) k h ↔ PoolAdjustThreadCountP5Is W h threads self q s k := by part_p poolAdjustThreadCountP5 PoolAdjustThreadCountP5Is [poolAdjustThreadCountP1_is, poolAdjustThreadCountP2_is, poolAdjustThreadCountP3_is, poolAdjustThreadCountP4_is]
/-- `ThreadPoolExecutor._adjust_thread_count`: If `_idle_semaphore.acquire(timeout=0)` is true nothing more is done: an idle thread will take the item. Else, if `len(_threads) < _max_workers`: a new `Thread` with the name `P_N`, P the prefix, or the executor if that is false, and N the number of threads, the target `_worker` and the arguments: a weak reference to the executor whose callback puts None into the queue, a new context of `_create_worker_context()` and the queue. It is started, and only then added to `_threads` and, with the queue, to `_threads_queues`. -/
def PoolAdjustThreadCountIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after idle_semaphore := W.attr "_idle_semaphore" self;
  after acquire := W.call "_.acquire(timeout=_)" [idle_semaphore, (W.int 0)];
  after b := W.truth acquire;
  if b = true then
    gives W.none
  else
    after q := W.attr "_work_queue" self;
    after threads := W.attr "_threads" self;
    PoolAdjustThreadCountP5Is W h threads self q s k
theorem poolAdjustThreadCount_only : Only (fun a s R => PoolAdjustThreadCountIs W a s (Ret R) (Err R)) (poolAdjustThreadCount W) := by same_p poolAdjustThreadCount PoolAdjustThreadCountIs [poolAdjustThreadCountP1_is, poolAdjustThreadCountP2_is, poolAdjustThreadCountP3_is, poolAdjustThreadCountP4_is, poolAdjustThreadCountP5_is]
/-- `ThreadPoolExecutor._adjust_thread_count.weakref_cb`: the callback of the weak reference: `q.put(None)` on the queue that `_work_queue` was when it was made; the reference is not looked at. -/
def PoolAdjustThreadCountWeakrefCbIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let q := a.1
  let x' := a.2
  then! W.call "_.put(_)" [q, W.none];
  gives W.none
theorem poolAdjustThreadCountWeakrefCb_only : Only (fun a s R => PoolAdjustThreadCountWeakrefCbIs W a s (Ret R) (Err R)) (poolAdjustThreadCountWeakrefCb W) := by same_p poolAdjustThreadCountWeakrefCb PoolAdjustThreadCountWeakrefCbIs []
/-- `ThreadPoolExecutor._initializer_failed`: With `_shutdown_lock` held: `_broken` is the text `A thread initializer failed, the thread pool is not usable anymore`; then the queue is emptied by `get_nowait()` until queue.Empty, and `set_exception(self.BROKEN(self._broken))` is called on the future of each item that is not None. `set_exception` on a future that was cancelled raises, and then the rest stays in the queue. -/
def PoolInitializerFailedIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after shutdown_lock := W.attr "_shutdown_lock" self;
  WithE W h shutdown_lock s k fun _ s k h =>
  put "_broken" self (W.s "A thread initializer failed, the thread pool is not usable anymore");
  While W h (fun (u : Unit) s k =>
    if true = true then
      let k := fun (left : Bool × O) (s : U) => (
        if left.1 = true then
          gives (.inr ())
        else
          if W.isNone left.2 = false then
            after future := W.attr "future" left.2;
            after broken := W.attr "_broken" self;
            after BROKEN := W.call "_.BROKEN(_)" [self, broken];
            then! W.call "_.set_exception(_)" [future, BROKEN];
            gives (.inl ())
          else
            gives (.inl ()) : Prop)
      let h := fun (exc : O) (s : U) => (
        if W.isExc "queue.Empty" exc = true then
          gives (true, W.none)
        else
          h exc s : Prop)
      after work_queue := W.attr "_work_queue" self;
      after work_item := W.call "_.get_nowait()" [work_queue];
      gives (false, work_item)
    else
      gives (.inr ())) n () s fun u2 s =>
  gives W.none
theorem poolInitializerFailed_only (n : Nat) : Only (fun a s R => PoolInitializerFailedIs W n a s (Ret R) (Err R)) (poolInitializerFailed W n) := by same_p poolInitializerFailed PoolInitializerFailedIs []
/-- `ThreadPoolExecutor.shutdown`: With `_shutdown_lock` held: `_shutdown` is True; if `cancel_futures` is true the queue is emptied by `get_nowait()` until queue.Empty, and the future of each item that is not None is cancelled; None is put into the queue. After the lock is free, if `wait` is true, `t.join()` for each of `_threads`. `wait` is True and `cancel_futures` False if they are left out. -/
def PoolShutdownIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let wait := a.2.1.getD (W.bool true)
  let cancel_futures := a.2.2.getD (W.bool false)
  after shutdown_lock := W.attr "_shutdown_lock" self;
  let k := fun (u : Unit) (s : U) => (
    after b2 := W.truth wait;
    if b2 = true then
      after threads := W.attr "_threads" self;
      Over W h n threads () (fun (u5 : Unit) typ s k =>
        then! W.call "_.join()" [typ];
        gives ()) s fun u6 s =>
      gives W.none
    else
      gives W.none : Prop)
  WithE W h shutdown_lock s k fun _ s k h =>
  put "_shutdown" self (W.bool true);
  after b := W.truth cancel_futures;
  let k := fun (u2 : Unit) (s : U) => (
    after work_queue2 := W.attr "_work_queue" self;
    then! W.call "_.put(_)" [work_queue2, W.none];
    gives () : Prop)
  if b = true then
    While W h (fun (u3 : Unit) s k =>
      if true = true then
        let k := fun (left : Bool × O) (s : U) => (
          if left.1 = true then
            gives (.inr ())
          else
            if W.isNone left.2 = false then
              after future := W.attr "future" left.2;
              then! W.call "_.cancel()" [future];
              gives (.inl ())
            else
              gives (.inl ()) : Prop)
        let h := fun (exc : O) (s : U) => (
          if W.isExc "queue.Empty" exc = true then
            gives (true, W.none)
          else
            h exc s : Prop)
        after work_queue := W.attr "_work_queue" self;
        after work_item := W.call "_.get_nowait()" [work_queue];
        gives (false, work_item)
      else
        gives (.inr ())) n () s fun u4 s =>
    gives ()
  else
    gives ()
theorem poolShutdown_only (n : Nat) : Only (fun a s R => PoolShutdownIs W n a s (Ret R) (Err R)) (poolShutdown W n) := by same_p poolShutdown PoolShutdownIs []
end
end PyLean.CoreLibs.FutMod
