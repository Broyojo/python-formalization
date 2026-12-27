import PyLean.CoreLibs.ThreadMod.Base

/-! Lib/threading.py: the excepthook, `Timer`, the other threads and the functions of the module, CPython 3.15.2, over the world of steps -/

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

/-- Lib/threading.py:1445-1493 -/
def makeInvokeExcepthook : Unit → M U O O := fun _ => do
  let old_excepthook ← W.call "excepthook" []
  let old_sys_excepthook ← W.call "_sys.excepthook" []
  if W.isNone old_excepthook = true then do
    raise (W.exc "RuntimeError" [(W.s "threading.excepthook is None")])
  else do
    if W.isNone old_sys_excepthook = true then do
      raise (W.exc "RuntimeError" [(W.s "sys.excepthook is None")])
    else do
      let local_sys ← W.call "_sys" []
      return (W.clo "invoke_excepthook" [old_excepthook, old_sys_excepthook, (W.glob "_sys.exc_info"), (W.glob "print"), local_sys])
/-- Lib/threading.py:1461-1491 -/
def invokeExcepthook : O × O × O × O × O × O → M U O O := fun (old_excepthook, old_sys_excepthook, sys_exc_info, local_print, local_sys, thread) => do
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
/-- Lib/threading.py:1507-1513 -/
def timerInit : O × O × O × Option O × Option O → M U O O := fun (self, interval, function, args', kwargs') => do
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
  let val2 ← (do
    if W.isNone kwargs = false then do
      return kwargs
    else do
      W.call "{}" [])
  W.setattr "kwargs" self val2
  let Event ← W.call "Event()" []
  W.setattr "finished" self Event
  return W.none
/-- Lib/threading.py:1515-1517 -/
def timerCancel : O → M U O O := fun self => do
  let finished ← W.attr "finished" self
  do_ W "_.set()" [finished]
  return W.none
/-- Lib/threading.py:1519-1523 -/
def timerRun : O → M U O O := fun self => do
  let finished ← W.attr "finished" self
  let interval ← W.attr "interval" self
  do_ W "_.wait(_)" [finished, interval]
  let finished2 ← W.attr "finished" self
  let is_set ← W.call "_.is_set()" [finished2]
  let b ← W.truth is_set
  let u ← (do
    if b = false then do
      let args ← W.attr "args" self
      let kwargs ← W.attr "kwargs" self
      do_ W "_.function(*_, **_)" [self, args, kwargs]
      return ()
    else do
      return ())
  let finished3 ← W.attr "finished" self
  do_ W "_.set()" [finished3]
  return W.none
/-- Lib/threading.py:1530-1538 -/
def mainThreadInit : O → M U O O := fun self => do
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
    let ident2 ← W.attr "_ident" self
    do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
    return W.none
/-- Lib/threading.py:1551-1560 -/
def dummyGuardInit : O × O → M U O O := fun (self, dummy_thread) => do
  W.setattr "_dummy_thread" self dummy_thread
  let ident ← W.attr "ident" dummy_thread
  W.setattr "_tident" self ident
  W.setattr "_track_dummy_thread_ref" (W.glob "_thread_local_info") self
  return W.none
/-- Lib/threading.py:1562-1565 -/
def dummyGuardDel : O × Option O × Option O → M U O O := fun (self, active_limbo_lock', active') => do
  let active_limbo_lock := active_limbo_lock'.getD (W.glob "_active_limbo_lock")
  let active := active'.getD (W.glob "_active")
  withE W active_limbo_lock fun _ => do
    let tident ← W.attr "_tident" self
    let get ← W.call "_.get(_)" [active, tident]
    let dummy_thread ← W.attr "_dummy_thread" self
    if W.same get dummy_thread = true then do
      let tident2 ← W.attr "_tident" self
      do_ W "_.pop(_, _)" [active, tident2, W.none]
      return W.none
    else do
      return W.none
/-- Lib/threading.py:1577-1587 -/
def dummyThreadInit : O → M U O O := fun self => do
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
  let u2 ← (do
    withE W active_limbo_lock fun _ => do
      let ident2 ← W.attr "_ident" self
      do_ W "_[_] = _" [(W.glob "_active"), ident2, self]
      return ())
  do_ W "_DeleteDummyThreadOnDel(_)" [self]
  return W.none
/-- Lib/threading.py:1589-1592 -/
def dummyThreadIsAlive : O → M U O O := fun self => do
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
    raise (W.exc "RuntimeError" [(W.s "thread is not alive")])
/-- Lib/threading.py:1594-1595 -/
def dummyThreadJoin : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  raise (W.exc "RuntimeError" [(W.s "cannot join a dummy thread")])
/-- Lib/threading.py:1597-1602 -/
def dummyThreadAfterFork : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
  let u ← (do
    if W.isNone new_ident = false then do
      W.setattr "__class__" self (W.glob "_MainThread")
      W.setattr "_name" self (W.s "MainThread")
      W.setattr "_daemonic" self (W.bool false)
      return ()
    else do
      return ())
  do_ W "Thread._after_fork(_, new_ident=_)" [self, new_ident]
  return W.none
/-- Lib/threading.py:1607-1617 -/
def currentThread : Unit → M U O O := fun _ => do
  tryX (do
    let get_ident ← W.call "get_ident()" []
    W.call "_[_]" [(W.glob "_active"), get_ident]) (on W "KeyError" fun exc => do
    W.call "_DummyThread()" [])
/-- Lib/threading.py:1619-1628 -/
def currentThreadOld : Unit → M U O O := fun _ => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "currentThread() is deprecated, use current_thread() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.call "current_thread()" []
/-- Lib/threading.py:1630-1640 -/
def activeCount : Unit → M U O O := fun _ => do
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let len ← W.num "len(_)" [(W.glob "_active")]
    let len2 ← W.num "len(_)" [(W.glob "_limbo")]
    W.call "_ + _" [(W.int len), (W.int len2)]
/-- Lib/threading.py:1642-1651 -/
def activeCountOld : Unit → M U O O := fun _ => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "activeCount() is deprecated, use active_count() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.call "active_count()" []
/-- Lib/threading.py:1653-1655 -/
def enumerateInner : Unit → M U O O := fun _ => do
  let values ← W.call "_active.values()" []
  let list ← W.call "list(_)" [values]
  let values2 ← W.call "_limbo.values()" []
  let list2 ← W.call "list(_)" [values2]
  W.call "_ + _" [list, list2]
/-- Lib/threading.py:1657-1666 -/
def enumerateAll : Unit → M U O O := fun _ => do
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let values ← W.call "_active.values()" []
    let list ← W.call "list(_)" [values]
    let values2 ← W.call "_limbo.values()" []
    let list2 ← W.call "list(_)" [values2]
    W.call "_ + _" [list, list2]
/-- Lib/threading.py:1672-1685 -/
def registerAtexit : O × O × O → M U O O := fun (func, arg, kwargs) => do
  let SHUTTING_DOWN ← W.call "_SHUTTING_DOWN" []
  let b ← W.truth SHUTTING_DOWN
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "can't register atexit after shutdown")])
  else do
    do_ W "_threading_atexits.append(_)" [(W.clo "lambda" [func, arg, kwargs])]
    return W.none
/-- Lib/threading.py:1685 -/
def registerAtexitCall : O × O × O → M U O O := fun (func, arg, kwargs) => do
  W.call "_(*_, **_)" [func, arg, kwargs]
/-- Lib/threading.py:1696-1721 -/
def shutdownAll (n : Nat) : Unit → M U O O := fun _ => do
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
        do_ W "_main_thread._os_thread_handle._set_done()" []
        return ()
      else do
        return ())
    do_ W "_thread_shutdown()" []
    return W.none
/-- Lib/threading.py:1724-1731 -/
def mainThread : Unit → M U O O := fun _ => do
  W.call "_main_thread" []
/-- Lib/threading.py:1734-1776 -/
def afterForkAll (n : Nat) : Unit → M U O O := fun _ => do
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
