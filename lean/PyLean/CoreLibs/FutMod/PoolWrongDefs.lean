import PyLean.CoreLibs.FutMod.Pool

/-! Functions that one could write in place of those of Pool.lean, each with one mistake of meaning. They are refuted in PoolWrong.lean. -/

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

/-- wakes no thread before it waits for them -/
def pythonExit_w1 (n : Nat) : Unit → M U O O := fun _ => do
  let u ← (do
    withE W (W.glob "_global_shutdown_lock") fun _ => do
      do_ W "_shutdown = _" [(W.bool true)]
      return ())
  let items ← W.call "_threads_queues.items()" []
  let items2 ← W.call "list(_)" [items]
  let u3 ← (do
    over W n items2 () fun (u2 : Unit) item => do
      let pr ← W.pair item
      return ())
  let u5 ← (do
    over W n items2 () fun (u4 : Unit) item2 => do
      let pr2 ← W.pair item2
      do_ W "_.join()" [pr2.1]
      return ())
  return W.none
/-- does not wait for the threads -/
def pythonExit_w2 (n : Nat) : Unit → M U O O := fun _ => do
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
      return ())
  return W.none
/-- does not say that the interpreter ends -/
def pythonExit_w3 (n : Nat) : Unit → M U O O := fun _ => do
  let u ← (do
    withE W (W.glob "_global_shutdown_lock") fun _ => do
      do_ W "_shutdown = _" [(W.bool false)]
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
/-- refuses what one can call -/
def workerContextPrepare_w1 : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  let u ← (do
    if W.isNone initializer = false then do
      let callable ← W.call "callable(_)" [initializer]
      let b ← W.truth callable
      if b = true then do
        raise (W.exc "TypeError" [(W.s "initializer must be a callable")])
      else do
        return ()
    else do
      return ())
  return (W.tup [(W.clo "create_context" [cls, initializer, initargs]), (W.clo "resolve_task" [])])
/-- forgets the initializer -/
def workerContextPrepare_w2 : O × O × O → M U O O := fun (cls, initializer, initargs) => do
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
  return (W.tup [(W.clo "create_context" [cls, initargs]), (W.clo "resolve_task" [])])
/-- gives the two functions in the other order -/
def workerContextPrepare_w3 : O × O × O → M U O O := fun (cls, initializer, initargs) => do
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
  return (W.tup [(W.clo "resolve_task" []), (W.clo "create_context" [cls, initializer, initargs])])
/-- changes the two arguments -/
def workerContextPrepareCreateContext_w1 : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  W.call "_(_, _)" [cls, initargs, initializer]
/-- changes the order of the task -/
def workerContextPrepareResolveTask_w1 : O × O × O → M U O O := fun (fn, args, kwargs) => do
  return (W.tup [fn, kwargs, args])
/-- forgets the initializer -/
def workerContextInit_w1 : O × O × O → M U O O := fun (self, initializer, initargs) => do
  W.setattr "initializer" self W.none
  W.setattr "initargs" self initargs
  return W.none
/-- forgets the arguments -/
def workerContextInit_w2 : O × O × O → M U O O := fun (self, initializer, initargs) => do
  W.setattr "initializer" self initializer
  W.setattr "initargs" self (W.tup [])
  return W.none
/-- calls the initializer only if there is none -/
def workerContextInitialize_w1 : O → M U O O := fun self => do
  let initializer ← W.attr "initializer" self
  if W.isNone initializer = true then do
    let initargs ← W.attr "initargs" self
    do_ W "_.initializer(*_)" [self, initargs]
    return W.none
  else do
    return W.none
/-- gives the arguments as one -/
def workerContextInitialize_w2 : O → M U O O := fun self => do
  let initializer ← W.attr "initializer" self
  if W.isNone initializer = false then do
    let initargs ← W.attr "initargs" self
    do_ W "_.initializer(_)" [self, initargs]
    return W.none
  else do
    return W.none
/-- gives the context -/
def workerContextFinalize_w1 (W : World U O) : O → M U O O := fun self => do
  return self
/-- drops the keywords -/
def workerContextRun_w1 : O × O → M U O O := fun (self, task) => do
  let tr ← W.triple task
  W.call "_(*_)" [tr.1, tr.2.1]
/-- drops the result -/
def workerContextRun_w2 : O × O → M U O O := fun (self, task) => do
  let tr ← W.triple task
  do_ W "_(*_, **_)" [tr.1, tr.2.1, tr.2.2]
  return W.none
/-- forgets the task -/
def workItemInit_w1 : O × O × O → M U O O := fun (self, future, task) => do
  W.setattr "future" self future
  W.setattr "task" self W.none
  return W.none
/-- takes the task for the future -/
def workItemInit_w2 : O × O × O → M U O O := fun (self, future, task) => do
  W.setattr "future" self task
  W.setattr "task" self task
  return W.none
/-- runs the cancelled tasks and no other -/
def workItemRun_w1 : O × O → M U O O := fun (self, ctx) => do
  let future ← W.attr "future" self
  let set_running_or_notify_cancel ← W.call "_.set_running_or_notify_cancel()" [future]
  let b ← W.truth set_running_or_notify_cancel
  if b = true then do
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
/-- lets KeyboardInterrupt out, so that the future is never done -/
def workItemRun_w2 : O × O → M U O O := fun (self, ctx) => do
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
        return (true, result)) (on W "Exception" fun exc => do
        let future2 ← W.attr "future" self
        do_ W "_.set_exception(_)" [future2, exc]
        return (false, W.none)))
    if fine.1 = true then do
      let future3 ← W.attr "future" self
      do_ W "_.set_result(_)" [future3, fine.2]
      return W.none
    else do
      return W.none
/-- forgets the result -/
def workItemRun_w3 : O × O → M U O O := fun (self, ctx) => do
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
        return true) (onAll fun exc => do
        let future2 ← W.attr "future" self
        do_ W "_.set_exception(_)" [future2, exc]
        return false))
    if fine = true then do
      let future3 ← W.attr "future" self
      do_ W "_.set_result(_)" [future3, W.none]
      return W.none
    else do
      return W.none
/-- does not wake the next thread -/
def workerRun_w1 (n : Nat) : O × O × O → M U O O := fun (executor_reference, ctx, work_queue) => do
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
/-- does not say that it is idle -/
def workerRun_w2 (n : Nat) : O × O × O → M U O O := fun (executor_reference, ctx, work_queue) => do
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
/-- does not run the item -/
def workerRun_w3 (n : Nat) : O × O × O → M U O O := fun (executor_reference, ctx, work_queue) => do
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
/-- does not say that the pool is broken -/
def workerRun_w4 (n : Nat) : O × O × O → M U O O := fun (executor_reference, ctx, work_queue) => do
  let left ← (do
    tryX (do
      do_ W "_.initialize()" [ctx]
      return (false, W.none, W.none)) (onAll fun exc => do
      do_ W "_base.LOGGER.critical(_, exc_info=_)" [(W.s "Exception in initializer:"), (W.bool true)]
      let executor ← W.call "_()" [executor_reference]
      let u ← (do
        if W.isNone executor = false then do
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
/-- changes the two arguments -/
def poolPrepareContext_w1 : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  W.call "WorkerContext.prepare(_, _)" [initargs, initializer]
/-- asks the class of the executor -/
def poolPrepareContext_w2 : O × O × O → M U O O := fun (cls, initializer, initargs) => do
  W.call "_.prepare(_, _)" [cls, initializer, initargs]
/-- takes a pool of no thread -/
def poolInit_w1 : O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, max_workers', thread_name_prefix', initializer', initargs', ctxkwargs') => do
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
  let b2 ← W.test "_ < _" [max_workers2, (W.int 0)]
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
/-- starts with an idle thread that is not there -/
def poolInit_w2 : O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, max_workers', thread_name_prefix', initializer', initargs', ctxkwargs') => do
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
    let Semaphore ← W.call "threading.Semaphore(_)" [(W.int 1)]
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
/-- forgets the four threads more -/
def poolInit_w3 : O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, max_workers', thread_name_prefix', initializer', initargs', ctxkwargs') => do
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
      W.call "min(_, _)" [(W.int 32), val]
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
    let val2 ← (do
      if b3 = true then do
        return thread_name_prefix
      else do
        let counter ← W.call "_._counter()" [self]
        let txt ← W.text counter
        return (W.str (cs "ThreadPoolExecutor-" ++ txt)))
    W.setattr "_thread_name_prefix" self val2
    return W.none
/-- keeps an empty prefix -/
def poolInit_w4 : O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, max_workers', thread_name_prefix', initializer', initargs', ctxkwargs') => do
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
    W.setattr "_thread_name_prefix" self thread_name_prefix
    return W.none
/-- starts no thread -/
def poolSubmit_w1 : O × O × O × O → M U O O := fun (self, fn, args, kwargs) => do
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
            return f
/-- does not put the item into the queue -/
def poolSubmit_w2 : O × O × O × O → M U O O := fun (self, fn, args, kwargs) => do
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
            do_ W "_._adjust_thread_count()" [self]
            return f
/-- takes work only after the shutdown -/
def poolSubmit_w3 : O × O × O × O → M U O O := fun (self, fn, args, kwargs) => do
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
        if b2 = false then do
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
def poolAdjustThreadCount_w1P1 (W : World U O) (b3 : Bool) (thread_name_prefix : O) (self : O) : M U O (O) := do
  if b3 = true then do
    return thread_name_prefix
  else do
    return self
/-- starts one thread too many -/
def poolAdjustThreadCount_w1 : O → M U O O := fun self => do
  let idle_semaphore ← W.attr "_idle_semaphore" self
  let acquire ← W.call "_.acquire(timeout=_)" [idle_semaphore, (W.int 0)]
  let b ← W.truth acquire
  if b = true then do
    return W.none
  else do
    let q ← W.attr "_work_queue" self
    let threads ← W.attr "_threads" self
    let len ← W.num "len(_)" [threads]
    let max_workers ← W.attr "_max_workers" self
    let b2 ← W.test "_ <= _" [(W.int len), max_workers]
    if b2 = true then do
      let thread_name_prefix ← W.attr "_thread_name_prefix" self
      let b3 ← W.truth thread_name_prefix
      let val ← poolAdjustThreadCount_w1P1 W b3 thread_name_prefix self
      let txt ← W.text val
      let txt2 ← W.text (W.int len)
      let ref ← W.call "weakref.ref(_, _)" [self, (W.clo "weakref_cb" [q])]
      let create_worker_context ← W.call "_._create_worker_context()" [self]
      let work_queue ← W.attr "_work_queue" self
      let typ ← W.call "threading.Thread(name=_, target=_, args=_)" [(W.str (txt ++ cs "_" ++ txt2)), (W.glob "_worker"), (W.tup [ref, create_worker_context, work_queue])]
      do_ W "_.start()" [typ]
      let threads2 ← W.attr "_threads" self
      do_ W "_.add(_)" [threads2, typ]
      let work_queue2 ← W.attr "_work_queue" self
      do_ W "_[_] = _" [(W.glob "_threads_queues"), typ, work_queue2]
      return W.none
    else do
      return W.none
/-- a part of the function below -/
def poolAdjustThreadCount_w2P1 (W : World U O) (b2 : Bool) (thread_name_prefix : O) (self : O) : M U O (O) := do
  if b2 = true then do
    return thread_name_prefix
  else do
    return self
/-- does not ask for an idle thread -/
def poolAdjustThreadCount_w2 : O → M U O O := fun self => do
  let q ← W.attr "_work_queue" self
  let threads ← W.attr "_threads" self
  let len ← W.num "len(_)" [threads]
  let max_workers ← W.attr "_max_workers" self
  let b ← W.test "_ < _" [(W.int len), max_workers]
  if b = true then do
    let thread_name_prefix ← W.attr "_thread_name_prefix" self
    let b2 ← W.truth thread_name_prefix
    let val ← poolAdjustThreadCount_w2P1 W b2 thread_name_prefix self
    let txt ← W.text val
    let txt2 ← W.text (W.int len)
    let ref ← W.call "weakref.ref(_, _)" [self, (W.clo "weakref_cb" [q])]
    let create_worker_context ← W.call "_._create_worker_context()" [self]
    let work_queue ← W.attr "_work_queue" self
    let typ ← W.call "threading.Thread(name=_, target=_, args=_)" [(W.str (txt ++ cs "_" ++ txt2)), (W.glob "_worker"), (W.tup [ref, create_worker_context, work_queue])]
    do_ W "_.start()" [typ]
    let threads2 ← W.attr "_threads" self
    do_ W "_.add(_)" [threads2, typ]
    let work_queue2 ← W.attr "_work_queue" self
    do_ W "_[_] = _" [(W.glob "_threads_queues"), typ, work_queue2]
    return W.none
  else do
    return W.none
/-- a part of the function below -/
def poolAdjustThreadCount_w3P1 (W : World U O) (b3 : Bool) (thread_name_prefix : O) (self : O) : M U O (O) := do
  if b3 = true then do
    return thread_name_prefix
  else do
    return self
/-- does not wake the threads when the executor is gone -/
def poolAdjustThreadCount_w3 : O → M U O O := fun self => do
  let idle_semaphore ← W.attr "_idle_semaphore" self
  let acquire ← W.call "_.acquire(timeout=_)" [idle_semaphore, (W.int 0)]
  let b ← W.truth acquire
  if b = true then do
    return W.none
  else do
    let q ← W.attr "_work_queue" self
    let threads ← W.attr "_threads" self
    let len ← W.num "len(_)" [threads]
    let max_workers ← W.attr "_max_workers" self
    let b2 ← W.test "_ < _" [(W.int len), max_workers]
    if b2 = true then do
      let thread_name_prefix ← W.attr "_thread_name_prefix" self
      let b3 ← W.truth thread_name_prefix
      let val ← poolAdjustThreadCount_w3P1 W b3 thread_name_prefix self
      let txt ← W.text val
      let txt2 ← W.text (W.int len)
      let ref ← W.call "weakref.ref(_, _)" [self, (W.clo "weakref_cb" [])]
      let create_worker_context ← W.call "_._create_worker_context()" [self]
      let work_queue ← W.attr "_work_queue" self
      let typ ← W.call "threading.Thread(name=_, target=_, args=_)" [(W.str (txt ++ cs "_" ++ txt2)), (W.glob "_worker"), (W.tup [ref, create_worker_context, work_queue])]
      do_ W "_.start()" [typ]
      let threads2 ← W.attr "_threads" self
      do_ W "_.add(_)" [threads2, typ]
      let work_queue2 ← W.attr "_work_queue" self
      do_ W "_[_] = _" [(W.glob "_threads_queues"), typ, work_queue2]
      return W.none
    else do
      return W.none
/-- a part of the function below -/
def poolAdjustThreadCount_w4P1 (W : World U O) (b3 : Bool) (thread_name_prefix : O) (self : O) : M U O (O) := do
  if b3 = true then do
    return thread_name_prefix
  else do
    return self
/-- does not count the thread -/
def poolAdjustThreadCount_w4 : O → M U O O := fun self => do
  let idle_semaphore ← W.attr "_idle_semaphore" self
  let acquire ← W.call "_.acquire(timeout=_)" [idle_semaphore, (W.int 0)]
  let b ← W.truth acquire
  if b = true then do
    return W.none
  else do
    let q ← W.attr "_work_queue" self
    let threads ← W.attr "_threads" self
    let len ← W.num "len(_)" [threads]
    let max_workers ← W.attr "_max_workers" self
    let b2 ← W.test "_ < _" [(W.int len), max_workers]
    if b2 = true then do
      let thread_name_prefix ← W.attr "_thread_name_prefix" self
      let b3 ← W.truth thread_name_prefix
      let val ← poolAdjustThreadCount_w4P1 W b3 thread_name_prefix self
      let txt ← W.text val
      let txt2 ← W.text (W.int len)
      let ref ← W.call "weakref.ref(_, _)" [self, (W.clo "weakref_cb" [q])]
      let create_worker_context ← W.call "_._create_worker_context()" [self]
      let work_queue ← W.attr "_work_queue" self
      let typ ← W.call "threading.Thread(name=_, target=_, args=_)" [(W.str (txt ++ cs "_" ++ txt2)), (W.glob "_worker"), (W.tup [ref, create_worker_context, work_queue])]
      do_ W "_.start()" [typ]
      let work_queue2 ← W.attr "_work_queue" self
      do_ W "_[_] = _" [(W.glob "_threads_queues"), typ, work_queue2]
      return W.none
    else do
      return W.none
/-- takes an item from the queue when the executor is gone -/
def poolAdjustThreadCountWeakrefCb_w1 : O × O → M U O O := fun (q, x') => do
  do_ W "_.get()" [q]
  return W.none
/-- forgets those who wait for the items -/
def poolInitializerFailed_w1 (n : Nat) : O → M U O O := fun self => do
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
              return (.inl ())
            else do
              return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none
/-- cancels the futures -/
def poolInitializerFailed_w2 (n : Nat) : O → M U O O := fun self => do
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
              do_ W "_.cancel()" [future]
              return (.inl ())
            else do
              return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none
/-- looks for the future of None -/
def poolInitializerFailed_w3 (n : Nat) : O → M U O O := fun self => do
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
            if W.isNone left.2 = true then do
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
/-- does not wake the threads -/
def poolShutdown_w1 (n : Nat) : O × Option O × Option O → M U O O := fun (self, wait', cancel_futures') => do
  let wait := wait'.getD (W.bool true)
  let cancel_futures := cancel_futures'.getD (W.bool false)
  let shutdown_lock ← W.attr "_shutdown_lock" self
  let u ← (do
    withE W shutdown_lock fun _ => do
      W.setattr "_shutdown" self (W.bool true)
      let b ← W.truth cancel_futures
      if b = true then do
        let u3 ← (do
          whileX W (fun (u2 : Unit) => do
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
  let b2 ← W.truth wait
  if b2 = true then do
    let threads ← W.attr "_threads" self
    let u5 ← (do
      over W n threads () fun (u4 : Unit) typ => do
        do_ W "_.join()" [typ]
        return ())
    return W.none
  else do
    return W.none
/-- waits only if it was told not to -/
def poolShutdown_w2 (n : Nat) : O × Option O × Option O → M U O O := fun (self, wait', cancel_futures') => do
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
  if b2 = false then do
    let threads ← W.attr "_threads" self
    let u6 ← (do
      over W n threads () fun (u5 : Unit) typ => do
        do_ W "_.join()" [typ]
        return ())
    return W.none
  else do
    return W.none
/-- cancels the futures if it was not asked to -/
def poolShutdown_w3 (n : Nat) : O × Option O × Option O → M U O O := fun (self, wait', cancel_futures') => do
  let wait := wait'.getD (W.bool true)
  let cancel_futures := cancel_futures'.getD (W.bool false)
  let shutdown_lock ← W.attr "_shutdown_lock" self
  let u ← (do
    withE W shutdown_lock fun _ => do
      W.setattr "_shutdown" self (W.bool true)
      let b ← W.truth cancel_futures
      let u2 ← (do
        if b = false then do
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
/-- does not say that it is shut down -/
def poolShutdown_w4 (n : Nat) : O × Option O × Option O → M U O O := fun (self, wait', cancel_futures') => do
  let wait := wait'.getD (W.bool true)
  let cancel_futures := cancel_futures'.getD (W.bool false)
  let shutdown_lock ← W.attr "_shutdown_lock" self
  let u ← (do
    withE W shutdown_lock fun _ => do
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
