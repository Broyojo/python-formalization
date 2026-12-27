import PyLean.CoreLibs.FutMod.Base

/-! Lib/concurrent/futures/thread.py, CPython 3.15.2, over the world of steps -/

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

/-- Lib/concurrent/futures/thread.py:23-31 -/
def pythonExit (n : Nat) : Unit → M U O O := fun _ => do
  let u ← (do
    withE W (W.glob "_global_shutdown_lock") fun _ => do
      do_ W "_shutdown = _" [(W.bool true)]
      return ())
  let items ← W.call "_threads_queues.items()" []
  let items2 ← W.call "list(_)" [items]
  let u3 ← (do
    over W n items2 () fun (u2 : Unit) item => do
      let pr ← W.pair item
      do_ W "_.put(_)" [pr.2, W.none]
      return ())
  let u5 ← (do
    over W n items2 () fun (u4 : Unit) item2 => do
      let pr2 ← W.pair item2
      do_ W "_.join()" [pr2.1]
      return ())
  return W.none
/-- Lib/concurrent/futures/thread.py:49-58 -/
def workerContextPrepare : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  let u ← (do
    if W.isNone initializer = false then do
      let callable ← W.call "callable(_)" [initializer]
      let b ← W.truth callable
      if b = false then do
        raise (W.exc "TypeError" [(W.s "initializer must be a callable")])
      else do
        return ()
    else do
      return ())
  return (W.tup [(W.clo "create_context" [cls, initializer, initargs]), (W.clo "resolve_task" [])])
/-- Lib/concurrent/futures/thread.py:54-55 -/
def workerContextPrepareCreateContext : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  W.call "_(_, _)" [cls, initializer, initargs]
/-- Lib/concurrent/futures/thread.py:56-57 -/
def workerContextPrepareResolveTask : O × O × O → M U O O := fun (fn, args, kwargs) => do
  return (W.tup [fn, args, kwargs])
/-- Lib/concurrent/futures/thread.py:60-62 -/
def workerContextInit : O × O × O → M U O O := fun (self, initializer, initargs) => do
  W.setattr "initializer" self initializer
  W.setattr "initargs" self initargs
  return W.none
/-- Lib/concurrent/futures/thread.py:64-66 -/
def workerContextInitialize : O → M U O O := fun self => do
  let initializer ← W.attr "initializer" self
  if W.isNone initializer = false then do
    let initargs ← W.attr "initargs" self
    do_ W "_.initializer(*_)" [self, initargs]
    return W.none
  else do
    return W.none
/-- Lib/concurrent/futures/thread.py:68-69 -/
def workerContextFinalize : O → M U O O := fun self => do
  return W.none
/-- Lib/concurrent/futures/thread.py:71-73 -/
def workerContextRun : O × O → M U O O := fun (self, task) => do
  let tr ← W.triple task
  W.call "_(*_, **_)" [tr.1, tr.2.1, tr.2.2]
/-- Lib/concurrent/futures/thread.py:77-79 -/
def workItemInit : O × O × O → M U O O := fun (self, future, task) => do
  W.setattr "future" self future
  W.setattr "task" self task
  return W.none
/-- Lib/concurrent/futures/thread.py:81-92 -/
def workItemRun : O × O → M U O O := fun (self, ctx) => do
  let future ← W.attr "future" self
  let set_running_or_notify_cancel ← W.call "_.set_running_or_notify_cancel()" [future]
  let b ← W.truth set_running_or_notify_cancel
  if b = false then do
    return W.none
  else do
    let fine ← (do
      tryX (do
        let task ← W.attr "task" self
        let result ← W.call "_.run(_)" [ctx, task]
        return (true, result)) (onAll fun exc => do
        let future2 ← W.attr "future" self
        do_ W "_.set_exception(_)" [future2, exc]
        return (false, W.none)))
    if fine.1 = true then do
      let future3 ← W.attr "future" self
      do_ W "_.set_result(_)" [future3, fine.2]
      return W.none
    else do
      return W.none
/-- Lib/concurrent/futures/thread.py:97-141 -/
def workerRun (n : Nat) : O × O × O → M U O O := fun (executor_reference, ctx, work_queue) => do
  let left ← (do
    tryX (do
      do_ W "_.initialize()" [ctx]
      return (false, W.none, W.none)) (onAll fun exc => do
      do_ W "_base.LOGGER.critical(_, exc_info=_)" [(W.s "Exception in initializer:"), (W.bool true)]
      let executor ← W.call "_()" [executor_reference]
      let u ← (do
        if W.isNone executor = false then do
          do_ W "_._initializer_failed()" [executor]
          return ()
        else do
          return ())
      return (true, W.none, executor)))
  if left.1 = true then do
    return left.2.1
  else do
    finallyX (do
      tryX (do
        let executor5 ← (do
          whileX W (fun (executor2 : O) => do
            if true = true then do
              let st ← (do
                tryX (do
                  let work_item2 ← W.call "_.get_nowait()" [work_queue]
                  return (executor2, work_item2)) (on W "queue.Empty" fun exc3 => do
                  let executor3 ← W.call "_()" [executor_reference]
                  let u2 ← (do
                    if W.isNone executor3 = false then do
                      let idle_semaphore ← W.attr "_idle_semaphore" executor3
                      do_ W "_.release()" [idle_semaphore]
                      return ()
                    else do
                      return ())
                  let work_item ← W.call "_.get(block=_)" [work_queue, (W.bool true)]
                  return (executor3, work_item)))
              if W.isNone st.2 = false then do
                do_ W "_.run(_)" [st.2, ctx]
                return (.inl st.1)
              else do
                let executor4 ← W.call "_()" [executor_reference]
                let b ← (do
                  let shutdown ← W.call "_shutdown" []
                  let b2 ← W.truth shutdown
                  if b2 = false then do
                    if W.isNone executor4 = false then do
                      let shutdown2 ← W.attr "_shutdown" executor4
                      W.truth shutdown2
                    else do
                      return true
                  else do
                    return true)
                if b = true then do
                  let u3 ← (do
                    if W.isNone executor4 = false then do
                      W.setattr "_shutdown" executor4 (W.bool true)
                      return ()
                    else do
                      return ())
                  do_ W "_.put(_)" [work_queue, W.none]
                  return (.inr executor4)
                else do
                  return (.inl executor4)
            else do
              return (.inr executor2)) n left.2.2)
        return W.none) (onAll fun exc2 => do
        do_ W "_base.LOGGER.critical(_, exc_info=_)" [(W.s "Exception in worker"), (W.bool true)]
        return W.none)) (do
      do_ W "_.finalize()" [ctx]
      return ())
/-- Lib/concurrent/futures/thread.py:157-159 -/
def poolPrepareContext : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  W.call "WorkerContext.prepare(_, _)" [initializer, initargs]
/-- Lib/concurrent/futures/thread.py:161-197 -/
def poolInit : O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, max_workers', thread_name_prefix', initializer', initargs', ctxkwargs') => do
  let max_workers := max_workers'.getD W.none
  let thread_name_prefix := thread_name_prefix'.getD (W.s "")
  let initializer := initializer'.getD W.none
  let initargs := initargs'.getD (W.tup [])
  let ctxkwargs := ctxkwargs'.getD W.none
  let max_workers2 ← (do
    if W.isNone max_workers = true then do
      let process_cpu_count ← W.call "os.process_cpu_count()" []
      let b ← W.truth process_cpu_count
      let val ← (do
        if b = true then do
          return process_cpu_count
        else do
          return (W.int 1))
      let val2 ← W.call "_ + _" [val, (W.int 4)]
      W.call "min(_, _)" [(W.int 32), val2]
    else do
      return max_workers)
  let b2 ← W.test "_ <= _" [max_workers2, (W.int 0)]
  if b2 = true then do
    raise (W.exc "ValueError" [(W.s "max_workers must be greater than 0")])
  else do
    let type ← W.call "type(_)" [self]
    let prepare_context ← W.call "_.prepare_context(_, _, **_)" [type, initializer, initargs, ctxkwargs]
    let pr ← W.pair prepare_context
    W.setattr "_create_worker_context" self pr.1
    W.setattr "_resolve_work_item_task" self pr.2
    W.setattr "_max_workers" self max_workers2
    let SimpleQueue ← W.call "queue.SimpleQueue()" []
    W.setattr "_work_queue" self SimpleQueue
    let Semaphore ← W.call "threading.Semaphore(_)" [(W.int 0)]
    W.setattr "_idle_semaphore" self Semaphore
    let set ← W.call "set()" []
    W.setattr "_threads" self set
    W.setattr "_broken" self (W.bool false)
    W.setattr "_shutdown" self (W.bool false)
    let Lock ← W.call "threading.Lock()" []
    W.setattr "_shutdown_lock" self Lock
    let b3 ← W.truth thread_name_prefix
    let val3 ← (do
      if b3 = true then do
        return thread_name_prefix
      else do
        let counter ← W.call "_._counter()" [self]
        let txt ← W.text counter
        return (W.str (cs "ThreadPoolExecutor-" ++ txt)))
    W.setattr "_thread_name_prefix" self val3
    return W.none
/-- Lib/concurrent/futures/thread.py:199-216 -/
def poolSubmit : O × O × O × O → M U O O := fun (self, fn, args, kwargs) => do
  let shutdown_lock ← W.attr "_shutdown_lock" self
  withE W shutdown_lock fun _ => do
    withE W (W.glob "_global_shutdown_lock") fun _ => do
      let broken ← W.attr "_broken" self
      let b ← W.truth broken
      if b = true then do
        let broken2 ← W.attr "_broken" self
        let BROKEN ← W.call "_.BROKEN(_)" [self, broken2]
        if W.isExc "BaseException" BROKEN = true then do
          raise BROKEN
        else do
          raise (W.exc "TypeError" [W.s "exceptions must derive from BaseException"])
      else do
        let shutdown ← W.attr "_shutdown" self
        let b2 ← W.truth shutdown
        if b2 = true then do
          raise (W.exc "RuntimeError" [(W.s "cannot schedule new futures after shutdown")])
        else do
          let shutdown2 ← W.call "_shutdown" []
          let b3 ← W.truth shutdown2
          if b3 = true then do
            raise (W.exc "RuntimeError" [(W.s "cannot schedule new futures after interpreter shutdown")])
          else do
            let f ← W.call "_base.Future()" []
            let task ← W.call "_._resolve_work_item_task(_, _, _)" [self, fn, args, kwargs]
            let w ← W.call "_WorkItem(_, _)" [f, task]
            let work_queue ← W.attr "_work_queue" self
            do_ W "_.put(_)" [work_queue, w]
            do_ W "_._adjust_thread_count()" [self]
            return f
/-- a part of the function below -/
def poolAdjustThreadCountP1 (W : World U O) (b3 : Bool) (thread_name_prefix : O) (self : O) : M U O (O) := do
  if b3 = true then do
    return thread_name_prefix
  else do
    return self
/-- a part of the function below -/
def poolAdjustThreadCountP2 (self : O) (typ : O) : M U O (O) := do
  let work_queue2 ← W.attr "_work_queue" self
  do_ W "_[_] = _" [(W.glob "_threads_queues"), typ, work_queue2]
  return W.none
/-- a part of the function below -/
def poolAdjustThreadCountP3 (self : O) (txt : T) (txt2 : T) (ref : O) (create_worker_context : O) : M U O (O) := do
  let work_queue ← W.attr "_work_queue" self
  let typ ← W.call "threading.Thread(name=_, target=_, args=_)" [(W.str (txt ++ cs "_" ++ txt2)), (W.glob "_worker"), (W.tup [ref, create_worker_context, work_queue])]
  do_ W "_.start()" [typ]
  let threads2 ← W.attr "_threads" self
  do_ W "_.add(_)" [threads2, typ]
  poolAdjustThreadCountP2 W self typ
/-- a part of the function below -/
def poolAdjustThreadCountP4 (b3 : Bool) (thread_name_prefix : O) (self : O) (len : Int) (q : O) : M U O (O) := do
  let val ← poolAdjustThreadCountP1 W b3 thread_name_prefix self
  let txt ← W.text val
  let txt2 ← W.text (W.int len)
  let ref ← W.call "weakref.ref(_, _)" [self, (W.clo "weakref_cb" [q])]
  let create_worker_context ← W.call "_._create_worker_context()" [self]
  poolAdjustThreadCountP3 W self txt txt2 ref create_worker_context
/-- a part of the function below -/
def poolAdjustThreadCountP5 (threads : O) (self : O) (q : O) : M U O (O) := do
  let len ← W.num "len(_)" [threads]
  let max_workers ← W.attr "_max_workers" self
  let b2 ← W.test "_ < _" [(W.int len), max_workers]
  if b2 = true then do
    let thread_name_prefix ← W.attr "_thread_name_prefix" self
    let b3 ← W.truth thread_name_prefix
    poolAdjustThreadCountP4 W b3 thread_name_prefix self len q
  else do
    return W.none
/-- Lib/concurrent/futures/thread.py:219-239 -/
def poolAdjustThreadCount : O → M U O O := fun self => do
  let idle_semaphore ← W.attr "_idle_semaphore" self
  let acquire ← W.call "_.acquire(timeout=_)" [idle_semaphore, (W.int 0)]
  let b ← W.truth acquire
  if b = true then do
    return W.none
  else do
    let q ← W.attr "_work_queue" self
    let threads ← W.attr "_threads" self
    poolAdjustThreadCountP5 W threads self q
/-- Lib/concurrent/futures/thread.py:226-227 -/
def poolAdjustThreadCountWeakrefCb : O × O → M U O O := fun (q, x') => do
  do_ W "_.put(_)" [q, W.none]
  return W.none
/-- Lib/concurrent/futures/thread.py:241-252 -/
def poolInitializerFailed (n : Nat) : O → M U O O := fun self => do
  let shutdown_lock ← W.attr "_shutdown_lock" self
  withE W shutdown_lock fun _ => do
    W.setattr "_broken" self (W.s "A thread initializer failed, the thread pool is not usable anymore")
    let u2 ← (do
      whileX W (fun (u : Unit) => do
        if true = true then do
          let left ← (do
            tryX (do
              let work_queue ← W.attr "_work_queue" self
              let work_item ← W.call "_.get_nowait()" [work_queue]
              return (false, work_item)) (on W "queue.Empty" fun exc => do
              return (true, W.none)))
          if left.1 = true then do
            return (.inr ())
          else do
            if W.isNone left.2 = false then do
              let future ← W.attr "future" left.2
              let broken ← W.attr "_broken" self
              let BROKEN ← W.call "_.BROKEN(_)" [self, broken]
              do_ W "_.set_exception(_)" [future, BROKEN]
              return (.inl ())
            else do
              return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none
/-- Lib/concurrent/futures/thread.py:254-273 -/
def poolShutdown (n : Nat) : O × Option O × Option O → M U O O := fun (self, wait', cancel_futures') => do
  let wait := wait'.getD (W.bool true)
  let cancel_futures := cancel_futures'.getD (W.bool false)
  let shutdown_lock ← W.attr "_shutdown_lock" self
  let u ← (do
    withE W shutdown_lock fun _ => do
      W.setattr "_shutdown" self (W.bool true)
      let b ← W.truth cancel_futures
      let u2 ← (do
        if b = true then do
          let u4 ← (do
            whileX W (fun (u3 : Unit) => do
              if true = true then do
                let left ← (do
                  tryX (do
                    let work_queue ← W.attr "_work_queue" self
                    let work_item ← W.call "_.get_nowait()" [work_queue]
                    return (false, work_item)) (on W "queue.Empty" fun exc => do
                    return (true, W.none)))
                if left.1 = true then do
                  return (.inr ())
                else do
                  if W.isNone left.2 = false then do
                    let future ← W.attr "future" left.2
                    do_ W "_.cancel()" [future]
                    return (.inl ())
                  else do
                    return (.inl ())
              else do
                return (.inr ())) n ())
          return ()
        else do
          return ())
      let work_queue2 ← W.attr "_work_queue" self
      do_ W "_.put(_)" [work_queue2, W.none]
      return ())
  let b2 ← W.truth wait
  if b2 = true then do
    let threads ← W.attr "_threads" self
    let u6 ← (do
      over W n threads () fun (u5 : Unit) typ => do
        do_ W "_.join()" [typ]
        return ())
    return W.none
  else do
    return W.none
end
end PyLean.CoreLibs.FutMod
