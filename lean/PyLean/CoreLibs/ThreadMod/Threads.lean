import PyLean.CoreLibs.ThreadMod.Base

/-! Lib/threading.py: `Thread`, CPython 3.15.2, over the world of steps -/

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

/-- Lib/threading.py:991-992 -/
def newName : O → M U O O := fun name_template => do
  let counter ← W.call "_counter()" []
  W.call "_ % _" [name_template, counter]
/-- a part of the function below -/
def threadInitP1 (daemon : O) : M U O (Bool) := do
  let b3 ← W.truth daemon
  if b3 = true then do
    let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
    let b4 ← W.truth daemon_threads_allowed
    return (!b4)
  else do
    return false
/-- a part of the function below -/
def threadInitP2 (b5 : Bool) (self : O) : M U O (Unit) := do
  if b5 = true then do
    W.setattr "_native_id" self W.none
    return ()
  else do
    return ()
/-- a part of the function below -/
def threadInitP3 (daemon : O) (self : O) : M U O (Unit) := do
  if W.isNone daemon = false then do
    let b2 ← threadInitP1 W daemon
    if b2 = true then do
      raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")])
    else do
      W.setattr "_daemonic" self daemon
      return ()
  else do
    let current_thread ← W.call "current_thread()" []
    let daemon2 ← W.attr "daemon" current_thread
    W.setattr "_daemonic" self daemon2
    return ()
/-- a part of the function below -/
def threadInitP4 (b : Bool) (name : O) (target : O) : M U O (O) := do
  if b = true then do
    let txt ← W.text name
    return (W.str txt)
  else do
    let name3 ← W.call "_newname(_)" [(W.s "Thread-%d")]
    if W.isNone target = false then do
      tryX (do
        let target_name ← W.attr "__name__" target
        let txt2 ← W.text target_name
        W.call "_ += _" [name3, (W.str (cs " (" ++ txt2 ++ cs ")"))]) (on W "AttributeError" fun exc => do
        return name3)
    else do
      return name3
/-- a part of the function below -/
def threadInitP5 (kwargs : O) : M U O (O) := do
  if W.isNone kwargs = true then do
    W.call "{}" []
  else do
    return kwargs
/-- a part of the function below -/
def threadInitP6 (self : O) : M U O (O) := do
  let stderr ← W.call "_sys.stderr" []
  W.setattr "_stderr" self stderr
  let make_invoke_excepthook ← W.call "_make_invoke_excepthook()" []
  W.setattr "_invoke_excepthook" self make_invoke_excepthook
  do_ W "_dangling.add(_)" [self]
  return W.none
/-- a part of the function below -/
def threadInitP7 (self : O) : M U O (O) := do
  W.setattr "_ident" self W.none
  let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
  let b5 ← W.truth HAVE_THREAD_NATIVE_ID
  let u2 ← threadInitP2 W b5 self
  let ThreadHandle ← W.call "_ThreadHandle()" []
  W.setattr "_os_thread_handle" self ThreadHandle
  let Event ← W.call "Event()" []
  W.setattr "_started" self Event
  W.setattr "_initialized" self (W.bool true)
  threadInitP6 W self
/-- Lib/threading.py:1017-1083 -/
def threadInit : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, group', target', name', args', kwargs', daemon', context') => do
  let group := group'.getD W.none
  let target := target'.getD W.none
  let name := name'.getD W.none
  let args := args'.getD (W.tup [])
  let kwargs := kwargs'.getD W.none
  let daemon := daemon'.getD W.none
  let context := context'.getD W.none
  if W.isNone group = false then do
    raise (W.exc "AssertionError" [(W.s "group argument must be None for now")])
  else do
    let kwargs2 ← threadInitP5 W kwargs
    let b ← W.truth name
    let name2 ← threadInitP4 W b name target
    W.setattr "_target" self target
    W.setattr "_name" self name2
    W.setattr "_args" self args
    W.setattr "_kwargs" self kwargs2
    let u ← threadInitP3 W daemon self
    W.setattr "_context" self context
    threadInitP7 W self
/-- Lib/threading.py:1085-1097 -/
def threadAfterFork : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
  let started ← W.attr "_started" self
  do_ W "_._at_fork_reinit()" [started]
  if W.isNone new_ident = false then do
    W.setattr "_ident" self new_ident
    let os_thread_handle ← W.attr "_os_thread_handle" self
    let ident ← W.attr "ident" os_thread_handle
    let b ← W.test "_ == _" [ident, new_ident]
    if b = false then do
      raise (W.exc "AssertionError" [])
    else do
      let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
      let b2 ← W.truth HAVE_THREAD_NATIVE_ID
      if b2 = true then do
        do_ W "_._set_native_id()" [self]
        return W.none
      else do
        return W.none
  else do
    return W.none
/-- Lib/threading.py:1099-1110 -/
def threadRepr : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() was not called")])
  else do
    let started ← W.attr "_started" self
    let is_set ← W.call "_.is_set()" [started]
    let b2 ← W.truth is_set
    let status ← (do
      if b2 = true then do
        return (W.s "started")
      else do
        return (W.s "initial"))
    let os_thread_handle ← W.attr "_os_thread_handle" self
    let is_done ← W.call "_.is_done()" [os_thread_handle]
    let b3 ← W.truth is_done
    let status2 ← (do
      if b3 = true then do
        return (W.s "stopped")
      else do
        return status)
    let daemonic ← W.attr "_daemonic" self
    let b4 ← W.truth daemonic
    let status3 ← (do
      if b4 = true then do
        W.call "_ += _" [status2, (W.s " daemon")]
      else do
        return status2)
    let ident ← W.attr "_ident" self
    let status5 ← (do
      if W.isNone ident = false then do
        let ident2 ← W.attr "_ident" self
        let val ← W.call "_ % _" [(W.s " %s"), ident2]
        W.call "_ += _" [status3, val]
      else do
        return status3)
    let class' ← W.attr "__class__" self
    let name ← W.attr "__name__" class'
    let txt ← W.text name
    let name2 ← W.attr "_name" self
    let txt2 ← W.text name2
    let txt3 ← W.text status5
    return (W.str (cs "<" ++ txt ++ cs "(" ++ txt2 ++ cs ", " ++ txt3 ++ cs ")>"))
/-- Lib/threading.py:1112-1148 -/
def threadStart : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "thread.__init__() not called")])
  else do
    let started ← W.attr "_started" self
    let is_set ← W.call "_.is_set()" [started]
    let b2 ← W.truth is_set
    if b2 = true then do
      raise (W.exc "RuntimeError" [(W.s "threads can only be started once")])
    else do
      let active_limbo_lock ← W.call "_active_limbo_lock" []
      let u ← (do
        withE W active_limbo_lock fun _ => do
          do_ W "_[_] = _" [(W.glob "_limbo"), self, self]
          return ())
      let context ← W.attr "_context" self
      let u2 ← (do
        if W.isNone context = true then do
          let thread_inherit_context ← W.call "_sys.flags.thread_inherit_context" []
          let b3 ← W.truth thread_inherit_context
          if b3 = true then do
            let copy_context ← W.call "_contextvars.copy_context()" []
            W.setattr "_context" self copy_context
            return ()
          else do
            let Context ← W.call "_contextvars.Context()" []
            W.setattr "_context" self Context
            return ()
        else do
          return ())
      let u3 ← (do
        tryX (do
          let bootstrap ← W.attr "_bootstrap" self
          let os_thread_handle ← W.attr "_os_thread_handle" self
          let daemon ← W.attr "daemon" self
          do_ W "_start_joinable_thread(_, handle=_, daemon=_)" [bootstrap, os_thread_handle, daemon]
          return ()) (on W "Exception" fun exc => do
          let active_limbo_lock2 ← W.call "_active_limbo_lock" []
          let u4 ← (do
            withE W active_limbo_lock2 fun _ => do
              do_ W "del _[_]" [(W.glob "_limbo"), self]
              return ())
          raise exc))
      let started2 ← W.attr "_started" self
      do_ W "_.wait()" [started2]
      return W.none
/-- Lib/threading.py:1150-1165 -/
def threadRun : O → M U O O := fun self => do
  finallyX (do
    let target ← W.attr "_target" self
    if W.isNone target = false then do
      let args ← W.attr "_args" self
      let kwargs ← W.attr "_kwargs" self
      do_ W "_._target(*_, **_)" [self, args, kwargs]
      return W.none
    else do
      return W.none) (do
    do_ W "del _._target" [self]
    do_ W "del _._args" [self]
    do_ W "del _._kwargs" [self]
    return ())
/-- Lib/threading.py:1167-1185 -/
def threadBootstrap : O → M U O O := fun self => do
  tryX (do
    do_ W "_._bootstrap_inner()" [self]
    return W.none) (onAll fun exc => do
    let b ← (do
      let daemonic ← W.attr "_daemonic" self
      let b2 ← W.truth daemonic
      if b2 = true then do
        let sys ← W.call "_sys" []
        return (W.isNone sys)
      else do
        return false)
    if b = true then do
      return W.none
    else do
      raise exc)
/-- Lib/threading.py:1187-1188 -/
def threadSetIdent : O → M U O O := fun self => do
  let get_ident ← W.call "get_ident()" []
  W.setattr "_ident" self get_ident
  return W.none
/-- Lib/threading.py:1191-1192 -/
def threadSetNativeId : O → M U O O := fun self => do
  let get_native_id ← W.call "get_native_id()" []
  W.setattr "_native_id" self get_native_id
  return W.none
/-- Lib/threading.py:1194-1200 -/
def threadSetOsName : O → M U O O := fun self => do
  let b ← (do
    let set_name ← W.call "_set_name" []
    if W.isNone set_name = false then do
      let name ← W.attr "_name" self
      let b2 ← W.truth name
      return (!b2)
    else do
      return true)
  if b = true then do
    return W.none
  else do
    tryX (do
      let name2 ← W.attr "_name" self
      do_ W "_set_name(_)" [name2]
      return W.none) (on W "OSError" fun exc => do
      return W.none)
/-- Lib/threading.py:1202-1223 -/
def threadBootstrapInner : O → M U O O := fun self => do
  finallyX (do
    do_ W "_._set_ident()" [self]
    let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
    let b ← W.truth HAVE_THREAD_NATIVE_ID
    let u ← (do
      if b = true then do
        do_ W "_._set_native_id()" [self]
        return ()
      else do
        return ())
    do_ W "_._set_os_name()" [self]
    let started ← W.attr "_started" self
    do_ W "_.set()" [started]
    let active_limbo_lock ← W.call "_active_limbo_lock" []
    let u2 ← (do
      withE W active_limbo_lock fun _ => do
        let ident ← W.attr "_ident" self
        do_ W "_[_] = _" [(W.glob "_active"), ident, self]
        do_ W "del _[_]" [(W.glob "_limbo"), self]
        return ())
    let trace_hook ← W.call "_trace_hook" []
    let b2 ← W.truth trace_hook
    let u3 ← (do
      if b2 = true then do
        let trace_hook2 ← W.call "_trace_hook" []
        do_ W "_sys.settrace(_)" [trace_hook2]
        return ()
      else do
        return ())
    let profile_hook ← W.call "_profile_hook" []
    let b3 ← W.truth profile_hook
    let u4 ← (do
      if b3 = true then do
        let profile_hook2 ← W.call "_profile_hook" []
        do_ W "_sys.setprofile(_)" [profile_hook2]
        return ()
      else do
        return ())
    tryX (do
      let context ← W.attr "_context" self
      let run ← W.attr "run" self
      do_ W "_.run(_)" [context, run]
      return W.none) (onAll fun exc => do
      do_ W "_._invoke_excepthook(_)" [self, self]
      return W.none)) (do
    do_ W "_._delete()" [self]
    return ())
/-- Lib/threading.py:1225-1228 -/
def threadDelete : O → M U O O := fun self => do
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let get_ident ← W.call "get_ident()" []
    do_ W "del _[_]" [(W.glob "_active"), get_ident]
    return W.none
/-- Lib/threading.py:1234-1270 -/
def threadJoin : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "Thread.__init__() not called")])
  else do
    let started ← W.attr "_started" self
    let is_set ← W.call "_.is_set()" [started]
    let b2 ← W.truth is_set
    if b2 = false then do
      raise (W.exc "RuntimeError" [(W.s "cannot join thread before it is started")])
    else do
      let current_thread ← W.call "current_thread()" []
      if W.same self current_thread = true then do
        raise (W.exc "RuntimeError" [(W.s "cannot join current thread")])
      else do
        let timeout2 ← (do
          if W.isNone timeout = false then do
            W.call "max(_, _)" [timeout, (W.int 0)]
          else do
            return timeout)
        let os_thread_handle ← W.attr "_os_thread_handle" self
        do_ W "_.join(_)" [os_thread_handle, timeout2]
        return W.none
/-- Lib/threading.py:1272-1281 -/
def threadName : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_name" self
/-- Lib/threading.py:1283-1288 -/
def threadNameSet : O × O → M U O O := fun (self, name) => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    let txt ← W.text name
    W.setattr "_name" self (W.str txt)
    let get_ident ← W.call "get_ident()" []
    let ident ← W.attr "_ident" self
    let b2 ← W.test "_ == _" [get_ident, ident]
    if b2 = true then do
      do_ W "_._set_os_name()" [self]
      return W.none
    else do
      return W.none
/-- Lib/threading.py:1290-1300 -/
def threadIdent : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_ident" self
/-- Lib/threading.py:1303-1312 -/
def threadNativeId : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_native_id" self
/-- Lib/threading.py:1314-1323 -/
def threadIsAlive : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    let started ← W.attr "_started" self
    let is_set ← W.call "_.is_set()" [started]
    let b2 ← W.truth is_set
    if b2 = false then do
      return is_set
    else do
      let os_thread_handle ← W.attr "_os_thread_handle" self
      let is_done ← W.call "_.is_done()" [os_thread_handle]
      let b3 ← W.truth is_done
      return (W.bool !b3)
/-- Lib/threading.py:1325-1338 -/
def threadDaemon : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_daemonic" self
/-- Lib/threading.py:1340-1348 -/
def threadDaemonSet : O × O → M U O O := fun (self, daemonic) => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "Thread.__init__() not called")])
  else do
    let b2 ← (do
      let b3 ← W.truth daemonic
      if b3 = true then do
        let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
        let b4 ← W.truth daemon_threads_allowed
        return (!b4)
      else do
        return false)
    if b2 = true then do
      raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this interpreter")])
    else do
      let started ← W.attr "_started" self
      let is_set ← W.call "_.is_set()" [started]
      let b5 ← W.truth is_set
      if b5 = true then do
        raise (W.exc "RuntimeError" [(W.s "cannot set daemon status of active thread")])
      else do
        W.setattr "_daemonic" self daemonic
        return W.none
/-- Lib/threading.py:1350-1359 -/
def threadIsDaemon : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isDaemon() is deprecated, get the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.attr "daemon" self
/-- Lib/threading.py:1361-1370 -/
def threadSetDaemon : O × O → M U O O := fun (self, daemonic) => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setDaemon() is deprecated, set the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.setattr "daemon" self daemonic
  return W.none
/-- Lib/threading.py:1372-1381 -/
def threadGetName : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "getName() is deprecated, get the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.attr "name" self
/-- Lib/threading.py:1383-1392 -/
def threadSetName : O × O → M U O O := fun (self, name) => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setName() is deprecated, set the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.setattr "name" self name
  return W.none
end
end PyLean.CoreLibs.ThreadMod
