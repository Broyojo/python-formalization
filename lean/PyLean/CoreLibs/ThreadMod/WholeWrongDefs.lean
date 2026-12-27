import PyLean.CoreLibs.ThreadMod.Whole

/-! Functions that one could write in place of those of Whole.lean, each with one mistake of meaning. They are refuted in WholeWrong.lean. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- does not see that `sys.excepthook` is None -/
def makeInvokeExcepthook_w1 : Unit → M U O O := fun _ => do
  let old_excepthook ← W.call "excepthook" []
  let old_sys_excepthook ← W.call "_sys.excepthook" []
  if W.isNone old_excepthook = true then do
    raise (W.exc "RuntimeError" [(W.s "threading.excepthook is None")])
  else do
    if false = true then do
      raise (W.exc "RuntimeError" [(W.s "sys.excepthook is None")])
    else do
      let local_sys ← W.call "_sys" []
      return (W.clo "invoke_excepthook" [old_excepthook, old_sys_excepthook, (W.glob "_sys.exc_info"), (W.glob "print"), local_sys])
/-- says the wrong name -/
def makeInvokeExcepthook_w2 : Unit → M U O O := fun _ => do
  let old_excepthook ← W.call "excepthook" []
  let old_sys_excepthook ← W.call "_sys.excepthook" []
  if W.isNone old_sys_excepthook = true then do
    raise (W.exc "RuntimeError" [(W.s "threading.excepthook is None")])
  else do
    if W.isNone old_sys_excepthook = true then do
      raise (W.exc "RuntimeError" [(W.s "sys.excepthook is None")])
    else do
      let local_sys ← W.call "_sys" []
      return (W.clo "invoke_excepthook" [old_excepthook, old_sys_excepthook, (W.glob "_sys.exc_info"), (W.glob "print"), local_sys])
/-- calls the hook that was set when the thread was made -/
def invokeExcepthook_w1 : O × O × O × O × O × O → M U O O := fun (old_excepthook, old_sys_excepthook, sys_exc_info, local_print, local_sys, thread) => do
  tryX (do
    let hook ← (do
      if W.isNone old_excepthook = true then do
        return old_excepthook
      else do
        return old_excepthook)
    let val2 ← W.call "_()" [sys_exc_info]
    let items ← W.items val2
    let args ← W.call "ExceptHookArgs(_)" [(W.lst (items ++ [thread]))]
    do_ W "_(_)" [hook, args]
    return W.none) (on W "Exception" fun exc => do
    W.setattr "__suppress_context__" exc (W.bool true)
    let b ← (do
      if W.isNone local_sys = false then do
        let stderr ← W.attr "stderr" local_sys
        return (!W.isNone stderr)
      else do
        return false)
    let stderr2 ← (do
      if b = true then do
        W.attr "stderr" local_sys
      else do
        W.attr "_stderr" thread)
    do_ W "_(_, file=_, flush=_)" [local_print, (W.s "Exception in threading.excepthook:"), stderr2, (W.bool true)]
    let b2 ← (do
      if W.isNone local_sys = false then do
        let excepthook ← W.attr "excepthook" local_sys
        return (!W.isNone excepthook)
      else do
        return false)
    let sys_excepthook ← (do
      if b2 = true then do
        W.attr "excepthook" local_sys
      else do
        return old_sys_excepthook)
    let val ← W.call "_()" [sys_exc_info]
    do_ W "_(*_)" [sys_excepthook, val]
    return W.none)
/-- loses the place for the message at the end -/
def invokeExcepthook_w2 : O × O × O × O × O × O → M U O O := fun (old_excepthook, old_sys_excepthook, sys_exc_info, local_print, local_sys, thread) => do
  tryX (do
    let hook ← W.call "excepthook" []
    let hook2 ← (do
      if W.isNone hook = true then do
        return old_excepthook
      else do
        return hook)
    let val2 ← W.call "_()" [sys_exc_info]
    let items ← W.items val2
    let args ← W.call "ExceptHookArgs(_)" [(W.lst (items ++ [thread]))]
    do_ W "_(_)" [hook2, args]
    return W.none) (on W "Exception" fun exc => do
    W.setattr "__suppress_context__" exc (W.bool true)
    let b ← (do
      if W.isNone local_sys = false then do
        let stderr ← W.attr "stderr" local_sys
        return (!W.isNone stderr)
      else do
        return false)
    let stderr2 ← (do
      if b = true then do
        W.attr "stderr" local_sys
      else do
        return W.none)
    do_ W "_(_, file=_, flush=_)" [local_print, (W.s "Exception in threading.excepthook:"), stderr2, (W.bool true)]
    let b2 ← (do
      if W.isNone local_sys = false then do
        let excepthook ← W.attr "excepthook" local_sys
        return (!W.isNone excepthook)
      else do
        return false)
    let sys_excepthook ← (do
      if b2 = true then do
        W.attr "excepthook" local_sys
      else do
        return old_sys_excepthook)
    let val ← W.call "_()" [sys_exc_info]
    do_ W "_(*_)" [sys_excepthook, val]
    return W.none)
/-- lets most exceptions of the hook out -/
def invokeExcepthook_w3 : O × O × O × O × O × O → M U O O := fun (old_excepthook, old_sys_excepthook, sys_exc_info, local_print, local_sys, thread) => do
  tryX (do
    let hook ← W.call "excepthook" []
    let hook2 ← (do
      if W.isNone hook = true then do
        return old_excepthook
      else do
        return hook)
    let val2 ← W.call "_()" [sys_exc_info]
    let items ← W.items val2
    let args ← W.call "ExceptHookArgs(_)" [(W.lst (items ++ [thread]))]
    do_ W "_(_)" [hook2, args]
    return W.none) (on W "ValueError" fun exc => do
    W.setattr "__suppress_context__" exc (W.bool true)
    let b ← (do
      if W.isNone local_sys = false then do
        let stderr ← W.attr "stderr" local_sys
        return (!W.isNone stderr)
      else do
        return false)
    let stderr2 ← (do
      if b = true then do
        W.attr "stderr" local_sys
      else do
        W.attr "_stderr" thread)
    do_ W "_(_, file=_, flush=_)" [local_print, (W.s "Exception in threading.excepthook:"), stderr2, (W.bool true)]
    let b2 ← (do
      if W.isNone local_sys = false then do
        let excepthook ← W.attr "excepthook" local_sys
        return (!W.isNone excepthook)
      else do
        return false)
    let sys_excepthook ← (do
      if b2 = true then do
        W.attr "excepthook" local_sys
      else do
        return old_sys_excepthook)
    let val ← W.call "_()" [sys_exc_info]
    do_ W "_(*_)" [sys_excepthook, val]
    return W.none)
/-- does not say which thread it was -/
def invokeExcepthook_w4 : O × O × O × O × O × O → M U O O := fun (old_excepthook, old_sys_excepthook, sys_exc_info, local_print, local_sys, thread) => do
  tryX (do
    let hook ← W.call "excepthook" []
    let hook2 ← (do
      if W.isNone hook = true then do
        return old_excepthook
      else do
        return hook)
    let val2 ← W.call "_()" [sys_exc_info]
    let items ← W.items val2
    let args ← W.call "ExceptHookArgs(_)" [(W.lst (items ++ [W.none]))]
    do_ W "_(_)" [hook2, args]
    return W.none) (on W "Exception" fun exc => do
    W.setattr "__suppress_context__" exc (W.bool true)
    let b ← (do
      if W.isNone local_sys = false then do
        let stderr ← W.attr "stderr" local_sys
        return (!W.isNone stderr)
      else do
        return false)
    let stderr2 ← (do
      if b = true then do
        W.attr "stderr" local_sys
      else do
        W.attr "_stderr" thread)
    do_ W "_(_, file=_, flush=_)" [local_print, (W.s "Exception in threading.excepthook:"), stderr2, (W.bool true)]
    let b2 ← (do
      if W.isNone local_sys = false then do
        let excepthook ← W.attr "excepthook" local_sys
        return (!W.isNone excepthook)
      else do
        return false)
    let sys_excepthook ← (do
      if b2 = true then do
        W.attr "excepthook" local_sys
      else do
        return old_sys_excepthook)
    let val ← W.call "_()" [sys_exc_info]
    do_ W "_(*_)" [sys_excepthook, val]
    return W.none)
/-- takes a new list in place of an empty one -/
def timerInit_w1 : O × O × O × Option O × Option O → M U O O := fun (self, interval, function, args', kwargs') => do
  let args := args'.getD W.none
  let kwargs := kwargs'.getD W.none
  do_ W "Thread.__init__(_)" [self]
  W.setattr "interval" self interval
  W.setattr "function" self function
  let b ← W.truth args
  let val ← (do
    if b = true then do
      return args
    else do
      W.call "[]" [])
  W.setattr "args" self val
  let val2 ← (do
    if W.isNone kwargs = false then do
      return kwargs
    else do
      W.call "{}" [])
  W.setattr "kwargs" self val2
  let Event ← W.call "Event()" []
  W.setattr "finished" self Event
  return W.none
/-- forgets the interval -/
def timerInit_w2 : O × O × O × Option O × Option O → M U O O := fun (self, interval, function, args', kwargs') => do
  let args := args'.getD W.none
  let kwargs := kwargs'.getD W.none
  do_ W "Thread.__init__(_)" [self]
  W.setattr "interval" self (W.int 0)
  W.setattr "function" self function
  let val ← (do
    if W.isNone args = false then do
      return args
    else do
      W.call "[]" [])
  W.setattr "args" self val
  let val2 ← (do
    if W.isNone kwargs = false then do
      return kwargs
    else do
      W.call "{}" [])
  W.setattr "kwargs" self val2
  let Event ← W.call "Event()" []
  W.setattr "finished" self Event
  return W.none
/-- loses the keywords -/
def timerInit_w3 : O × O × O × Option O × Option O → M U O O := fun (self, interval, function, args', kwargs') => do
  let args := args'.getD W.none
  let kwargs := kwargs'.getD W.none
  do_ W "Thread.__init__(_)" [self]
  W.setattr "interval" self interval
  W.setattr "function" self function
  let val ← (do
    if W.isNone args = false then do
      return args
    else do
      W.call "[]" [])
  W.setattr "args" self val
  let x'2 ← W.call "{}" []
  W.setattr "kwargs" self x'2
  let Event ← W.call "Event()" []
  W.setattr "finished" self Event
  return W.none
/-- does nothing -/
def timerCancel_w1 : O → M U O O := fun self => do
  return W.none
/-- only asks -/
def timerCancel_w2 : O → M U O O := fun self => do
  let finished ← W.attr "finished" self
  W.call "_.is_set()" [finished]
/-- calls the function after a cancel -/
def timerRun_w1 : O → M U O O := fun self => do
  let finished ← W.attr "finished" self
  let interval ← W.attr "interval" self
  do_ W "_.wait(_)" [finished, interval]
  let u ← (do
    if true = true then do
      let args ← W.attr "args" self
      let kwargs ← W.attr "kwargs" self
      do_ W "_.function(*_, **_)" [self, args, kwargs]
      return ()
    else do
      return ())
  let finished2 ← W.attr "finished" self
  do_ W "_.set()" [finished2]
  return W.none
/-- does not wait -/
def timerRun_w2 : O → M U O O := fun self => do
  let finished ← W.attr "finished" self
  let is_set ← W.call "_.is_set()" [finished]
  let b ← W.truth is_set
  let u ← (do
    if b = false then do
      let args ← W.attr "args" self
      let kwargs ← W.attr "kwargs" self
      do_ W "_.function(*_, **_)" [self, args, kwargs]
      return ()
    else do
      return ())
  let finished2 ← W.attr "finished" self
  do_ W "_.set()" [finished2]
  return W.none
/-- loses the keywords -/
def timerRun_w3 : O → M U O O := fun self => do
  let finished ← W.attr "finished" self
  let interval ← W.attr "interval" self
  do_ W "_.wait(_)" [finished, interval]
  let finished2 ← W.attr "finished" self
  let is_set ← W.call "_.is_set()" [finished2]
  let b ← W.truth is_set
  let u ← (do
    if b = false then do
      let args ← W.attr "args" self
      do_ W "_.function(*_)" [self, args]
      return ()
    else do
      return ())
  let finished3 ← W.attr "finished" self
  do_ W "_.set()" [finished3]
  return W.none
/-- is not started -/
def mainThreadInit_w1 : O → M U O O := fun self => do
  do_ W "Thread.__init__(_, name=_, daemon=_)" [self, (W.s "MainThread"), (W.bool false)]
  let get_main_thread_ident ← W.call "_get_main_thread_ident()" []
  W.setattr "_ident" self get_main_thread_ident
  let ident ← W.attr "_ident" self
  let make_thread_handle ← W.call "_make_thread_handle(_)" [ident]
  W.setattr "_os_thread_handle" self make_thread_handle
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b ← W.truth HAVE_THREAD_NATIVE_ID
  let u ← (do
    if b = true then do
      do_ W "_._set_native_id()" [self]
      return ()
    else do
      return ())
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let ident2 ← W.attr "_ident" self
    do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
    return W.none
/-- stands among the threads that have not started -/
def mainThreadInit_w2 : O → M U O O := fun self => do
  do_ W "Thread.__init__(_, name=_, daemon=_)" [self, (W.s "MainThread"), (W.bool false)]
  let started ← W.attr "_started" self
  do_ W "_.set()" [started]
  let get_main_thread_ident ← W.call "_get_main_thread_ident()" []
  W.setattr "_ident" self get_main_thread_ident
  let ident ← W.attr "_ident" self
  let make_thread_handle ← W.call "_make_thread_handle(_)" [ident]
  W.setattr "_os_thread_handle" self make_thread_handle
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b ← W.truth HAVE_THREAD_NATIVE_ID
  let u ← (do
    if b = true then do
      do_ W "_._set_native_id()" [self]
      return ()
    else do
      return ())
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    do_ W "_[_] = _" [(W.glob "_limbo"), self, self]
    return W.none
/-- is a daemon thread -/
def mainThreadInit_w3 : O → M U O O := fun self => do
  do_ W "Thread.__init__(_, name=_, daemon=_)" [self, (W.s "MainThread"), (W.bool true)]
  let started ← W.attr "_started" self
  do_ W "_.set()" [started]
  let get_main_thread_ident ← W.call "_get_main_thread_ident()" []
  W.setattr "_ident" self get_main_thread_ident
  let ident ← W.attr "_ident" self
  let make_thread_handle ← W.call "_make_thread_handle(_)" [ident]
  W.setattr "_os_thread_handle" self make_thread_handle
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b ← W.truth HAVE_THREAD_NATIVE_ID
  let u ← (do
    if b = true then do
      do_ W "_._set_native_id()" [self]
      return ()
    else do
      return ())
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let ident2 ← W.attr "_ident" self
    do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
    return W.none
/-- is gone at once -/
def dummyGuardInit_w1 : O × O → M U O O := fun (self, dummy_thread) => do
  W.setattr "_dummy_thread" self dummy_thread
  let ident ← W.attr "ident" dummy_thread
  W.setattr "_tident" self ident
  return W.none
/-- goes past the property -/
def dummyGuardInit_w2 : O × O → M U O O := fun (self, dummy_thread) => do
  W.setattr "_dummy_thread" self dummy_thread
  let ident ← W.attr "_ident" dummy_thread
  W.setattr "_tident" self ident
  W.setattr "_track_dummy_thread_ref" (W.glob "_thread_local_info") self
  return W.none
/-- takes out another thread that has the same ident by now -/
def dummyGuardDel_w1 : O × Option O × Option O → M U O O := fun (self, active_limbo_lock', active') => do
  let active_limbo_lock := active_limbo_lock'.getD (W.glob "_active_limbo_lock")
  let active := active'.getD (W.glob "_active")
  withE W active_limbo_lock fun _ => do
    let tident ← W.attr "_tident" self
    let get ← W.call "_.get(_)" [active, tident]
    if W.isNone get = false then do
      let tident2 ← W.attr "_tident" self
      do_ W "_.pop(_, _)" [active, tident2, W.none]
      return W.none
    else do
      return W.none
/-- leaves the thread among the running ones -/
def dummyGuardDel_w2 : O × Option O × Option O → M U O O := fun (self, active_limbo_lock', active') => do
  let active_limbo_lock := active_limbo_lock'.getD (W.glob "_active_limbo_lock")
  let active := active'.getD (W.glob "_active")
  withE W active_limbo_lock fun _ => do
    let tident ← W.attr "_tident" self
    let get ← W.call "_.get(_)" [active, tident]
    let dummy_thread ← W.attr "_dummy_thread" self
    if W.same get dummy_thread = true then do
      return W.none
    else do
      return W.none
/-- is a daemon thread where that is not allowed -/
def dummyThreadInit_w1 : O → M U O O := fun self => do
  let newname ← W.call "_newname(_)" [(W.s "Dummy-%d")]
  do_ W "Thread.__init__(_, name=_, daemon=_)" [self, newname, (W.bool true)]
  let started ← W.attr "_started" self
  do_ W "_.set()" [started]
  do_ W "_._set_ident()" [self]
  let ident ← W.attr "_ident" self
  let make_thread_handle ← W.call "_make_thread_handle(_)" [ident]
  W.setattr "_os_thread_handle" self make_thread_handle
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b ← W.truth HAVE_THREAD_NATIVE_ID
  let u ← (do
    if b = true then do
      do_ W "_._set_native_id()" [self]
      return ()
    else do
      return ())
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  let u2 ← (do
    withE W active_limbo_lock fun _ => do
      let ident2 ← W.attr "_ident" self
      do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
      return ())
  do_ W "_DeleteDummyThreadOnDel(_)" [self]
  return W.none
/-- stays among the running threads for ever -/
def dummyThreadInit_w2 : O → M U O O := fun self => do
  let newname ← W.call "_newname(_)" [(W.s "Dummy-%d")]
  let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
  do_ W "Thread.__init__(_, name=_, daemon=_)" [self, newname, daemon_threads_allowed]
  let started ← W.attr "_started" self
  do_ W "_.set()" [started]
  do_ W "_._set_ident()" [self]
  let ident ← W.attr "_ident" self
  let make_thread_handle ← W.call "_make_thread_handle(_)" [ident]
  W.setattr "_os_thread_handle" self make_thread_handle
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b ← W.truth HAVE_THREAD_NATIVE_ID
  let u ← (do
    if b = true then do
      do_ W "_._set_native_id()" [self]
      return ()
    else do
      return ())
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let ident2 ← W.attr "_ident" self
    do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
    return W.none
/-- has no ident -/
def dummyThreadInit_w3 : O → M U O O := fun self => do
  let newname ← W.call "_newname(_)" [(W.s "Dummy-%d")]
  let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
  do_ W "Thread.__init__(_, name=_, daemon=_)" [self, newname, daemon_threads_allowed]
  let started ← W.attr "_started" self
  do_ W "_.set()" [started]
  let ident ← W.attr "_ident" self
  let make_thread_handle ← W.call "_make_thread_handle(_)" [ident]
  W.setattr "_os_thread_handle" self make_thread_handle
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b ← W.truth HAVE_THREAD_NATIVE_ID
  let u ← (do
    if b = true then do
      do_ W "_._set_native_id()" [self]
      return ()
    else do
      return ())
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  let u2 ← (do
    withE W active_limbo_lock fun _ => do
      let ident2 ← W.attr "_ident" self
      do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
      return ())
  do_ W "_DeleteDummyThreadOnDel(_)" [self]
  return W.none
/-- says False -/
def dummyThreadIsAlive_w1 : O → M U O O := fun self => do
  let b ← (do
    let os_thread_handle ← W.attr "_os_thread_handle" self
    let is_done ← W.call "_.is_done()" [os_thread_handle]
    let b2 ← W.truth is_done
    if b2 = false then do
      let started ← W.attr "_started" self
      let is_set ← W.call "_.is_set()" [started]
      W.truth is_set
    else do
      return false)
  if b = true then do
    return (W.bool true)
  else do
    return (W.bool false)
/-- does not ask if it is started -/
def dummyThreadIsAlive_w2 : O → M U O O := fun self => do
  let os_thread_handle ← W.attr "_os_thread_handle" self
  let is_done ← W.call "_.is_done()" [os_thread_handle]
  let b ← W.truth is_done
  if b = false then do
    return (W.bool true)
  else do
    raise (W.exc "RuntimeError" [(W.s "thread is not alive")])
/-- waits -/
def dummyThreadJoin_w1 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let os_thread_handle ← W.attr "_os_thread_handle" self
  do_ W "_.join(_)" [os_thread_handle, timeout]
  return W.none
/-- raises another class -/
def dummyThreadJoin_w2 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  raise (W.exc "AssertionError" [(W.s "cannot join a dummy thread")])
/-- stays a dummy thread -/
def dummyThreadAfterFork_w1 : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
  let u ← (do
    if W.isNone new_ident = false then do
      W.setattr "_name" self (W.s "MainThread")
      W.setattr "_daemonic" self (W.bool false)
      return ()
    else do
      return ())
  do_ W "Thread._after_fork(_, new_ident=_)" [self, new_ident]
  return W.none
/-- loses the new ident -/
def dummyThreadAfterFork_w2 : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
  let u ← (do
    if W.isNone new_ident = false then do
      W.setattr "__class__" self (W.glob "_MainThread")
      W.setattr "_name" self (W.s "MainThread")
      W.setattr "_daemonic" self (W.bool false)
      return ()
    else do
      return ())
  do_ W "Thread._after_fork(_, new_ident=_)" [self, W.none]
  return W.none
/-- is a daemon thread -/
def dummyThreadAfterFork_w3 : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
  let u ← (do
    if W.isNone new_ident = false then do
      W.setattr "__class__" self (W.glob "_MainThread")
      W.setattr "_name" self (W.s "MainThread")
      W.setattr "_daemonic" self (W.bool true)
      return ()
    else do
      return ())
  do_ W "Thread._after_fork(_, new_ident=_)" [self, new_ident]
  return W.none
/-- gives None for a thread that it does not know -/
def currentThread_w1 : Unit → M U O O := fun _ => do
  tryX (do
    let get_ident ← W.call "get_ident()" []
    W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "KeyError" fun exc => do
    return W.none)
/-- lets the KeyError out -/
def currentThread_w2 : Unit → M U O O := fun _ => do
  tryX (do
    let get_ident ← W.call "get_ident()" []
    W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "ValueError" fun exc => do
    W.call "_DummyThread()" [])
/-- gives None -/
def currentThreadOld_w1 : Unit → M U O O := fun _ => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "currentThread() is deprecated, use current_thread() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  do_ W "current_thread()" []
  return W.none
/-- gives the main thread -/
def currentThreadOld_w2 : Unit → M U O O := fun _ => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "currentThread() is deprecated, use current_thread() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.call "main_thread()" []
/-- leaves out the threads that are being started -/
def activeCount_w1 : Unit → M U O O := fun _ => do
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let len ← W.num "len(_)" [(W.glob "_active")]
    return (W.int len)
/-- does not take the lock -/
def activeCount_w2 : Unit → M U O O := fun _ => do
  let len ← W.num "len(_)" [(W.glob "_active")]
  let len2 ← W.num "len(_)" [(W.glob "_limbo")]
  W.call "_ + _" [(W.int len), (W.int len2)]
/-- gives None -/
def activeCountOld_w1 : Unit → M U O O := fun _ => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "activeCount() is deprecated, use active_count() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  do_ W "active_count()" []
  return W.none
/-- leaves out the threads that are being started -/
def activeCountOld_w2 : Unit → M U O O := fun _ => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "activeCount() is deprecated, use active_count() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  let len ← W.num "len(_)" [(W.glob "_active")]
  return (W.int len)
/-- turns the lists round -/
def enumerateInner_w1 : Unit → M U O O := fun _ => do
  let values ← W.call "_limbo.values()" []
  let list ← W.call "list(_)" [values]
  let values2 ← W.call "_active.values()" []
  let list2 ← W.call "list(_)" [values2]
  W.call "_ + _" [list, list2]
/-- leaves out the threads that are being started -/
def enumerateInner_w2 : Unit → M U O O := fun _ => do
  let values ← W.call "_active.values()" []
  W.call "list(_)" [values]
/-- does not take the lock -/
def enumerateAll_w1 : Unit → M U O O := fun _ => do
  let values ← W.call "_active.values()" []
  let list ← W.call "list(_)" [values]
  let values2 ← W.call "_limbo.values()" []
  let list2 ← W.call "list(_)" [values2]
  W.call "_ + _" [list, list2]
/-- leaves out the threads that are being started -/
def enumerateAll_w2 : Unit → M U O O := fun _ => do
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let values ← W.call "_active.values()" []
    W.call "list(_)" [values]
/-- takes a function that nobody will call -/
def registerAtexit_w1 : O × O × O → M U O O := fun (func, arg, kwargs) => do
  if false = true then do
    raise (W.exc "RuntimeError" [(W.s "can't register atexit after shutdown")])
  else do
    do_ W "_threading_atexits.append(_)" [(W.clo "lambda" [func, arg, kwargs])]
    return W.none
/-- takes the arguments for the keywords -/
def registerAtexit_w2 : O × O × O → M U O O := fun (func, arg, kwargs) => do
  let SHUTTING_DOWN ← W.call "_SHUTTING_DOWN" []
  let b ← W.truth SHUTTING_DOWN
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "can't register atexit after shutdown")])
  else do
    do_ W "_threading_atexits.append(_)" [(W.clo "lambda" [func, arg])]
    return W.none
/-- calls the function at once -/
def registerAtexit_w3 : O × O × O → M U O O := fun (func, arg, kwargs) => do
  let SHUTTING_DOWN ← W.call "_SHUTTING_DOWN" []
  let b ← W.truth SHUTTING_DOWN
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "can't register atexit after shutdown")])
  else do
    do_ W "_(*_, **_)" [func, arg, kwargs]
    return W.none
/-- gives the arguments as one -/
def registerAtexitCall_w1 : O × O × O → M U O O := fun (func, arg, kwargs) => do
  W.call "_(_, **_)" [func, arg, kwargs]
/-- turns the two round -/
def registerAtexitCall_w2 : O × O × O → M U O O := fun (func, arg, kwargs) => do
  W.call "_(*_, **_)" [func, kwargs, arg]
/-- calls them in the order in which they came -/
def shutdownAll_w1 (n : Nat) : Unit → M U O O := fun _ => do
  let b ← (do
    let is_done ← W.call "_main_thread._os_thread_handle.is_done()" []
    let b2 ← W.truth is_done
    if b2 = true then do
      let is_main_interpreter ← W.call "_is_main_interpreter()" []
      W.truth is_main_interpreter
    else do
      return false)
  if b = true then do
    W.call "_thread_shutdown()" []
  else do
    do_ W "_SHUTTING_DOWN = _" [(W.bool true)]
    let u2 ← (do
      over W n (W.glob "_threading_atexits") () fun (u : Unit) atexit_call => do
        do_ W "_()" [atexit_call]
        return ())
    let is_main_interpreter2 ← W.call "_is_main_interpreter()" []
    let b4 ← W.truth is_main_interpreter2
    let u3 ← (do
      if b4 = true then do
        do_ W "_main_thread._os_thread_handle._set_done()" []
        return ()
      else do
        return ())
    do_ W "_thread_shutdown()" []
    return W.none
/-- goes on taking functions -/
def shutdownAll_w2 (n : Nat) : Unit → M U O O := fun _ => do
  let b ← (do
    let is_done ← W.call "_main_thread._os_thread_handle.is_done()" []
    let b2 ← W.truth is_done
    if b2 = true then do
      let is_main_interpreter ← W.call "_is_main_interpreter()" []
      W.truth is_main_interpreter
    else do
      return false)
  if b = true then do
    W.call "_thread_shutdown()" []
  else do
    let reversed ← W.call "reversed(_)" [(W.glob "_threading_atexits")]
    let u2 ← (do
      over W n reversed () fun (u : Unit) atexit_call => do
        do_ W "_()" [atexit_call]
        return ())
    let is_main_interpreter2 ← W.call "_is_main_interpreter()" []
    let b4 ← W.truth is_main_interpreter2
    let u3 ← (do
      if b4 = true then do
        do_ W "_main_thread._os_thread_handle._set_done()" []
        return ()
      else do
        return ())
    do_ W "_thread_shutdown()" []
    return W.none
/-- leaves the main thread running for those that join it -/
def shutdownAll_w3 (n : Nat) : Unit → M U O O := fun _ => do
  let b ← (do
    let is_done ← W.call "_main_thread._os_thread_handle.is_done()" []
    let b2 ← W.truth is_done
    if b2 = true then do
      let is_main_interpreter ← W.call "_is_main_interpreter()" []
      W.truth is_main_interpreter
    else do
      return false)
  if b = true then do
    W.call "_thread_shutdown()" []
  else do
    do_ W "_SHUTTING_DOWN = _" [(W.bool true)]
    let reversed ← W.call "reversed(_)" [(W.glob "_threading_atexits")]
    let u2 ← (do
      over W n reversed () fun (u : Unit) atexit_call => do
        do_ W "_()" [atexit_call]
        return ())
    let is_main_interpreter2 ← W.call "_is_main_interpreter()" []
    let b4 ← W.truth is_main_interpreter2
    let u3 ← (do
      if b4 = true then do
        return ()
      else do
        return ())
    do_ W "_thread_shutdown()" []
    return W.none
/-- gives the running thread -/
def mainThread_w1 : Unit → M U O O := fun _ => do
  W.call "current_thread()" []
/-- looks it up again -/
def mainThread_w2 : Unit → M U O O := fun _ => do
  let get_main_thread_ident ← W.call "_get_main_thread_ident()" []
  W.call "_active.get(_)" [get_main_thread_ident]
/-- keeps the threads that were being started -/
def afterForkAll_w1 (n : Nat) : Unit → M U O O := fun _ => do
  let RLock ← W.call "RLock()" []
  do_ W "_active_limbo_lock = _" [RLock]
  let new_active ← W.call "{}" []
  let current ← (do
    tryX (do
      let get_ident ← W.call "get_ident()" []
      W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "KeyError" fun exc => do
      W.call "_MainThread()" []))
  do_ W "_main_thread = _" [current]
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let enumerate ← W.call "_enumerate()" []
    let threads ← W.call "set(_)" [enumerate]
    do_ W "_.update(_)" [threads, (W.glob "_dangling")]
    let u2 ← (do
      over W n threads () fun (u : Unit) thread => do
        if W.same thread current = true then do
          let ident ← W.call "get_ident()" []
          do_ W "_._after_fork(new_ident=_)" [thread, ident]
          do_ W "_[_] = _" [new_active, ident, thread]
          return ()
        else do
          do_ W "_._after_fork()" [thread]
          return ())
    do_ W "_active.clear()" []
    do_ W "_active.update(_)" [new_active]
    let len ← W.num "len(_)" [(W.glob "_active")]
    let b ← W.test "_ == _" [(W.int len), (W.int 1)]
    if b = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- forgets the threads that are no longer active -/
def afterForkAll_w2 (n : Nat) : Unit → M U O O := fun _ => do
  let RLock ← W.call "RLock()" []
  do_ W "_active_limbo_lock = _" [RLock]
  let new_active ← W.call "{}" []
  let current ← (do
    tryX (do
      let get_ident ← W.call "get_ident()" []
      W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "KeyError" fun exc => do
      W.call "_MainThread()" []))
  do_ W "_main_thread = _" [current]
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let enumerate ← W.call "_enumerate()" []
    let threads ← W.call "set(_)" [enumerate]
    let u2 ← (do
      over W n threads () fun (u : Unit) thread => do
        if W.same thread current = true then do
          let ident ← W.call "get_ident()" []
          do_ W "_._after_fork(new_ident=_)" [thread, ident]
          do_ W "_[_] = _" [new_active, ident, thread]
          return ()
        else do
          do_ W "_._after_fork()" [thread]
          return ())
    do_ W "_limbo.clear()" []
    do_ W "_active.clear()" []
    do_ W "_active.update(_)" [new_active]
    let len ← W.num "len(_)" [(W.glob "_active")]
    let b ← W.test "_ == _" [(W.int len), (W.int 1)]
    if b = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- keeps the old main thread -/
def afterForkAll_w3 (n : Nat) : Unit → M U O O := fun _ => do
  let RLock ← W.call "RLock()" []
  do_ W "_active_limbo_lock = _" [RLock]
  let new_active ← W.call "{}" []
  let current ← (do
    tryX (do
      let get_ident ← W.call "get_ident()" []
      W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "KeyError" fun exc => do
      W.call "_MainThread()" []))
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let enumerate ← W.call "_enumerate()" []
    let threads ← W.call "set(_)" [enumerate]
    do_ W "_.update(_)" [threads, (W.glob "_dangling")]
    let u2 ← (do
      over W n threads () fun (u : Unit) thread => do
        if W.same thread current = true then do
          let ident ← W.call "get_ident()" []
          do_ W "_._after_fork(new_ident=_)" [thread, ident]
          do_ W "_[_] = _" [new_active, ident, thread]
          return ()
        else do
          do_ W "_._after_fork()" [thread]
          return ())
    do_ W "_limbo.clear()" []
    do_ W "_active.clear()" []
    do_ W "_active.update(_)" [new_active]
    let len ← W.num "len(_)" [(W.glob "_active")]
    let b ← W.test "_ == _" [(W.int len), (W.int 1)]
    if b = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- leaves the locks of the other threads as they are -/
def afterForkAll_w4 (n : Nat) : Unit → M U O O := fun _ => do
  let RLock ← W.call "RLock()" []
  do_ W "_active_limbo_lock = _" [RLock]
  let new_active ← W.call "{}" []
  let current ← (do
    tryX (do
      let get_ident ← W.call "get_ident()" []
      W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "KeyError" fun exc => do
      W.call "_MainThread()" []))
  do_ W "_main_thread = _" [current]
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let enumerate ← W.call "_enumerate()" []
    let threads ← W.call "set(_)" [enumerate]
    do_ W "_.update(_)" [threads, (W.glob "_dangling")]
    let u2 ← (do
      over W n threads () fun (u : Unit) thread => do
        if W.same thread current = true then do
          let ident ← W.call "get_ident()" []
          do_ W "_._after_fork(new_ident=_)" [thread, ident]
          do_ W "_[_] = _" [new_active, ident, thread]
          return ()
        else do
          return ())
    do_ W "_limbo.clear()" []
    do_ W "_active.clear()" []
    do_ W "_active.update(_)" [new_active]
    let len ← W.num "len(_)" [(W.glob "_active")]
    let b ← W.test "_ == _" [(W.int len), (W.int 1)]
    if b = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
end
end PyLean.CoreLibs.ThreadMod
