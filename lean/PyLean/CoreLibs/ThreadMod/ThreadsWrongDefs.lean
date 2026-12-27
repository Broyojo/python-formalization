import PyLean.CoreLibs.ThreadMod.Threads

/-! Functions that one could write in place of those of Threads.lean, each with one mistake of meaning. They are refuted in ThreadsWrong.lean. -/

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

/-- leaves the number out -/
def newName_w1 (W : World U O) : O → M U O O := fun name_template => do
  return name_template
/-- always takes 1 -/
def newName_w2 : O → M U O O := fun name_template => do
  W.call "_ % _" [name_template, (W.int 1)]
/-- takes daemon=False for no daemon argument -/
def threadInit_w1 : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, group', target', name', args', kwargs', daemon', context') => do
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
    let kwargs2 ← (do
      if W.isNone kwargs = true then do
        W.call "{}" []
      else do
        return kwargs)
    let b ← W.truth name
    let name2 ← (do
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
          return name3)
    W.setattr "_target" self target
    W.setattr "_name" self name2
    W.setattr "_args" self args
    W.setattr "_kwargs" self kwargs2
    let b2 ← W.truth daemon
    let u ← (do
      if b2 = true then do
        let b3 ← (do
          let b4 ← W.truth daemon
          if b4 = true then do
            let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
            let b5 ← W.truth daemon_threads_allowed
            return (!b5)
          else do
            return false)
        if b3 = true then do
          raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")])
        else do
          W.setattr "_daemonic" self daemon
          return ()
      else do
        let current_thread ← W.call "current_thread()" []
        let daemon2 ← W.attr "daemon" current_thread
        W.setattr "_daemonic" self daemon2
        return ())
    W.setattr "_context" self context
    W.setattr "_ident" self W.none
    let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
    let b6 ← W.truth HAVE_THREAD_NATIVE_ID
    let u2 ← (do
      if b6 = true then do
        W.setattr "_native_id" self W.none
        return ()
      else do
        return ())
    let ThreadHandle ← W.call "_ThreadHandle()" []
    W.setattr "_os_thread_handle" self ThreadHandle
    let Event ← W.call "Event()" []
    W.setattr "_started" self Event
    W.setattr "_initialized" self (W.bool true)
    let stderr ← W.call "_sys.stderr" []
    W.setattr "_stderr" self stderr
    let make_invoke_excepthook ← W.call "_make_invoke_excepthook()" []
    W.setattr "_invoke_excepthook" self make_invoke_excepthook
    do_ W "_dangling.add(_)" [self]
    return W.none
/-- forgets the context -/
def threadInit_w2 : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, group', target', name', args', kwargs', daemon', context') => do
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
    let kwargs2 ← (do
      if W.isNone kwargs = true then do
        W.call "{}" []
      else do
        return kwargs)
    let b ← W.truth name
    let name2 ← (do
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
          return name3)
    W.setattr "_target" self target
    W.setattr "_name" self name2
    W.setattr "_args" self args
    W.setattr "_kwargs" self kwargs2
    let u ← (do
      if W.isNone daemon = false then do
        let b2 ← (do
          let b3 ← W.truth daemon
          if b3 = true then do
            let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
            let b4 ← W.truth daemon_threads_allowed
            return (!b4)
          else do
            return false)
        if b2 = true then do
          raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")])
        else do
          W.setattr "_daemonic" self daemon
          return ()
      else do
        let current_thread ← W.call "current_thread()" []
        let daemon2 ← W.attr "daemon" current_thread
        W.setattr "_daemonic" self daemon2
        return ())
    W.setattr "_context" self W.none
    W.setattr "_ident" self W.none
    let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
    let b5 ← W.truth HAVE_THREAD_NATIVE_ID
    let u2 ← (do
      if b5 = true then do
        W.setattr "_native_id" self W.none
        return ()
      else do
        return ())
    let ThreadHandle ← W.call "_ThreadHandle()" []
    W.setattr "_os_thread_handle" self ThreadHandle
    let Event ← W.call "Event()" []
    W.setattr "_started" self Event
    W.setattr "_initialized" self (W.bool true)
    let stderr ← W.call "_sys.stderr" []
    W.setattr "_stderr" self stderr
    let make_invoke_excepthook ← W.call "_make_invoke_excepthook()" []
    W.setattr "_invoke_excepthook" self make_invoke_excepthook
    do_ W "_dangling.add(_)" [self]
    return W.none
/-- takes a new dict in place of an empty one -/
def threadInit_w3 : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, group', target', name', args', kwargs', daemon', context') => do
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
    let b ← W.truth kwargs
    let kwargs2 ← (do
      if b = false then do
        W.call "{}" []
      else do
        return kwargs)
    let b2 ← W.truth name
    let name2 ← (do
      if b2 = true then do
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
          return name3)
    W.setattr "_target" self target
    W.setattr "_name" self name2
    W.setattr "_args" self args
    W.setattr "_kwargs" self kwargs2
    let u ← (do
      if W.isNone daemon = false then do
        let b3 ← (do
          let b4 ← W.truth daemon
          if b4 = true then do
            let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
            let b5 ← W.truth daemon_threads_allowed
            return (!b5)
          else do
            return false)
        if b3 = true then do
          raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")])
        else do
          W.setattr "_daemonic" self daemon
          return ()
      else do
        let current_thread ← W.call "current_thread()" []
        let daemon2 ← W.attr "daemon" current_thread
        W.setattr "_daemonic" self daemon2
        return ())
    W.setattr "_context" self context
    W.setattr "_ident" self W.none
    let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
    let b6 ← W.truth HAVE_THREAD_NATIVE_ID
    let u2 ← (do
      if b6 = true then do
        W.setattr "_native_id" self W.none
        return ()
      else do
        return ())
    let ThreadHandle ← W.call "_ThreadHandle()" []
    W.setattr "_os_thread_handle" self ThreadHandle
    let Event ← W.call "Event()" []
    W.setattr "_started" self Event
    W.setattr "_initialized" self (W.bool true)
    let stderr ← W.call "_sys.stderr" []
    W.setattr "_stderr" self stderr
    let make_invoke_excepthook ← W.call "_make_invoke_excepthook()" []
    W.setattr "_invoke_excepthook" self make_invoke_excepthook
    do_ W "_dangling.add(_)" [self]
    return W.none
/-- hides every exception of `__name__` -/
def threadInit_w4 : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, group', target', name', args', kwargs', daemon', context') => do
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
    let kwargs2 ← (do
      if W.isNone kwargs = true then do
        W.call "{}" []
      else do
        return kwargs)
    let b ← W.truth name
    let name2 ← (do
      if b = true then do
        let txt ← W.text name
        return (W.str txt)
      else do
        let name3 ← W.call "_newname(_)" [(W.s "Thread-%d")]
        if W.isNone target = false then do
          tryX (do
            let target_name ← W.attr "__name__" target
            let txt2 ← W.text target_name
            W.call "_ += _" [name3, (W.str (cs " (" ++ txt2 ++ cs ")"))]) (on W "Exception" fun exc => do
            return name3)
        else do
          return name3)
    W.setattr "_target" self target
    W.setattr "_name" self name2
    W.setattr "_args" self args
    W.setattr "_kwargs" self kwargs2
    let u ← (do
      if W.isNone daemon = false then do
        let b2 ← (do
          let b3 ← W.truth daemon
          if b3 = true then do
            let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
            let b4 ← W.truth daemon_threads_allowed
            return (!b4)
          else do
            return false)
        if b2 = true then do
          raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")])
        else do
          W.setattr "_daemonic" self daemon
          return ()
      else do
        let current_thread ← W.call "current_thread()" []
        let daemon2 ← W.attr "daemon" current_thread
        W.setattr "_daemonic" self daemon2
        return ())
    W.setattr "_context" self context
    W.setattr "_ident" self W.none
    let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
    let b5 ← W.truth HAVE_THREAD_NATIVE_ID
    let u2 ← (do
      if b5 = true then do
        W.setattr "_native_id" self W.none
        return ()
      else do
        return ())
    let ThreadHandle ← W.call "_ThreadHandle()" []
    W.setattr "_os_thread_handle" self ThreadHandle
    let Event ← W.call "Event()" []
    W.setattr "_started" self Event
    W.setattr "_initialized" self (W.bool true)
    let stderr ← W.call "_sys.stderr" []
    W.setattr "_stderr" self stderr
    let make_invoke_excepthook ← W.call "_make_invoke_excepthook()" []
    W.setattr "_invoke_excepthook" self make_invoke_excepthook
    do_ W "_dangling.add(_)" [self]
    return W.none
/-- does not count the thread as one that may be left -/
def threadInit_w5 : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, group', target', name', args', kwargs', daemon', context') => do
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
    let kwargs2 ← (do
      if W.isNone kwargs = true then do
        W.call "{}" []
      else do
        return kwargs)
    let b ← W.truth name
    let name2 ← (do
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
          return name3)
    W.setattr "_target" self target
    W.setattr "_name" self name2
    W.setattr "_args" self args
    W.setattr "_kwargs" self kwargs2
    let u ← (do
      if W.isNone daemon = false then do
        let b2 ← (do
          let b3 ← W.truth daemon
          if b3 = true then do
            let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
            let b4 ← W.truth daemon_threads_allowed
            return (!b4)
          else do
            return false)
        if b2 = true then do
          raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")])
        else do
          W.setattr "_daemonic" self daemon
          return ()
      else do
        let current_thread ← W.call "current_thread()" []
        let daemon2 ← W.attr "daemon" current_thread
        W.setattr "_daemonic" self daemon2
        return ())
    W.setattr "_context" self context
    W.setattr "_ident" self W.none
    let HAVE_THREAD_NATIVE_ID ← W.call "_HAVE_THREAD_NATIVE_ID" []
    let b5 ← W.truth HAVE_THREAD_NATIVE_ID
    let u2 ← (do
      if b5 = true then do
        W.setattr "_native_id" self W.none
        return ()
      else do
        return ())
    let ThreadHandle ← W.call "_ThreadHandle()" []
    W.setattr "_os_thread_handle" self ThreadHandle
    let Event ← W.call "Event()" []
    W.setattr "_started" self Event
    W.setattr "_initialized" self (W.bool true)
    let stderr ← W.call "_sys.stderr" []
    W.setattr "_stderr" self stderr
    let make_invoke_excepthook ← W.call "_make_invoke_excepthook()" []
    W.setattr "_invoke_excepthook" self make_invoke_excepthook
    return W.none
/-- asks the handle -/
def threadAfterFork_w1 : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
  let started ← W.attr "_started" self
  do_ W "_._at_fork_reinit()" [started]
  if W.isNone new_ident = false then do
    let os_thread_handle ← W.attr "_os_thread_handle" self
    let ident ← W.attr "ident" os_thread_handle
    W.setattr "_ident" self ident
    let os_thread_handle2 ← W.attr "_os_thread_handle" self
    let ident2 ← W.attr "ident" os_thread_handle2
    let b ← W.test "_ == _" [ident2, new_ident]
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
/-- keeps the number of the parent -/
def threadAfterFork_w2 : O × Option O → M U O O := fun (self, new_ident') => do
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
        return W.none
      else do
        return W.none
  else do
    return W.none
/-- keeps a lock that a dead thread may hold -/
def threadAfterFork_w3 : O × Option O → M U O O := fun (self, new_ident') => do
  let new_ident := new_ident'.getD W.none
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
/-- leaves an ident of 0 out -/
def threadRepr_w1 : O → M U O O := fun self => do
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
    let b5 ← W.truth ident
    let status5 ← (do
      if b5 = true then do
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
/-- says daemon for the others -/
def threadRepr_w2 : O → M U O O := fun self => do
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
      if b4 = false then do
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
/-- never says stopped -/
def threadRepr_w3 : O → M U O O := fun self => do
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
        return (W.s "started")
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
/-- leaves a thread that did not start in `_limbo` -/
def threadStart_w1 : O → M U O O := fun self => do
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
              return ())
          raise exc))
      let started2 ← W.attr "_started" self
      do_ W "_.wait()" [started2]
      return W.none
/-- does not wait until the thread runs -/
def threadStart_w2 : O → M U O O := fun self => do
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
      tryX (do
        let bootstrap ← W.attr "_bootstrap" self
        let os_thread_handle ← W.attr "_os_thread_handle" self
        let daemon ← W.attr "daemon" self
        do_ W "_start_joinable_thread(_, handle=_, daemon=_)" [bootstrap, os_thread_handle, daemon]
        return W.none) (on W "Exception" fun exc => do
        let active_limbo_lock2 ← W.call "_active_limbo_lock" []
        let u3 ← (do
          withE W active_limbo_lock2 fun _ => do
            do_ W "del _[_]" [(W.glob "_limbo"), self]
            return ())
        raise exc)
/-- does nothing the second time -/
def threadStart_w3 : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "thread.__init__() not called")])
  else do
    let started ← W.attr "_started" self
    let is_set ← W.call "_.is_set()" [started]
    let b2 ← W.truth is_set
    if b2 = true then do
      return W.none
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
/-- cleans up only after a RuntimeError -/
def threadStart_w4 : O → M U O O := fun self => do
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
          return ()) (on W "RuntimeError" fun exc => do
          let active_limbo_lock2 ← W.call "_active_limbo_lock" []
          let u4 ← (do
            withE W active_limbo_lock2 fun _ => do
              do_ W "del _[_]" [(W.glob "_limbo"), self]
              return ())
          raise exc))
      let started2 ← W.attr "_started" self
      do_ W "_.wait()" [started2]
      return W.none
/-- does not call a target that is false -/
def threadRun_w1 : O → M U O O := fun self => do
  finallyX (do
    let target ← W.attr "_target" self
    let b ← W.truth target
    if b = true then do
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
/-- loses the keywords -/
def threadRun_w2 : O → M U O O := fun self => do
  finallyX (do
    let target ← W.attr "_target" self
    if W.isNone target = false then do
      let args ← W.attr "_args" self
      do_ W "_._target(*_)" [self, args]
      return W.none
    else do
      return W.none) (do
    do_ W "del _._target" [self]
    do_ W "del _._args" [self]
    do_ W "del _._kwargs" [self]
    return ())
/-- keeps the arguments alive -/
def threadRun_w3 : O → M U O O := fun self => do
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
    return ())
/-- hides each exception of a daemon thread -/
def threadBootstrap_w1 : O → M U O O := fun self => do
  tryX (do
    do_ W "_._bootstrap_inner()" [self]
    return W.none) (onAll fun exc => do
    let daemonic ← W.attr "_daemonic" self
    let b ← W.truth daemonic
    if b = true then do
      return W.none
    else do
      raise exc)
/-- hides the exceptions of other threads at the end -/
def threadBootstrap_w2 : O → M U O O := fun self => do
  tryX (do
    do_ W "_._bootstrap_inner()" [self]
    return W.none) (onAll fun exc => do
    let sys ← W.call "_sys" []
    if W.isNone sys = true then do
      return W.none
    else do
      raise exc)
/-- hides every exception -/
def threadBootstrap_w3 : O → M U O O := fun self => do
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
      return W.none)
/-- takes the number of the system -/
def threadSetIdent_w1 : O → M U O O := fun self => do
  let get_native_id ← W.call "get_native_id()" []
  W.setattr "_ident" self get_native_id
  return W.none
/-- sets the wrong field -/
def threadSetIdent_w2 : O → M U O O := fun self => do
  let get_ident ← W.call "get_ident()" []
  W.setattr "_native_id" self get_ident
  return W.none
/-- takes the ident -/
def threadSetNativeId_w1 : O → M U O O := fun self => do
  let get_ident ← W.call "get_ident()" []
  W.setattr "_native_id" self get_ident
  return W.none
/-- sets the wrong field -/
def threadSetNativeId_w2 : O → M U O O := fun self => do
  let get_native_id ← W.call "get_native_id()" []
  W.setattr "_ident" self get_native_id
  return W.none
/-- ignores another exception -/
def threadSetOsName_w1 : O → M U O O := fun self => do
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
      return W.none) (on W "ValueError" fun exc => do
      return W.none)
/-- sets the empty name too -/
def threadSetOsName_w2 : O → M U O O := fun self => do
  let set_name ← W.call "_set_name" []
  if W.isNone set_name = true then do
    return W.none
  else do
    tryX (do
      let name ← W.attr "_name" self
      do_ W "_set_name(_)" [name]
      return W.none) (on W "OSError" fun exc => do
      return W.none)
/-- asks the property -/
def threadSetOsName_w3 : O → M U O O := fun self => do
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
      let name2 ← W.attr "name" self
      do_ W "_set_name(_)" [name2]
      return W.none) (on W "OSError" fun exc => do
      return W.none)
/-- tells the starter after it is among the running threads -/
def threadBootstrapInner_w1 : O → M U O O := fun self => do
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
    let active_limbo_lock ← W.call "_active_limbo_lock" []
    let u2 ← (do
      withE W active_limbo_lock fun _ => do
        let ident ← W.attr "_ident" self
        do_ W "_[_] = _" [(W.glob "_active"), ident, self]
        do_ W "del _[_]" [(W.glob "_limbo"), self]
        return ())
    let started ← W.attr "_started" self
    do_ W "_.set()" [started]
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
/-- hides the exception of run -/
def threadBootstrapInner_w2 : O → M U O O := fun self => do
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
      return W.none)) (do
    do_ W "_._delete()" [self]
    return ())
/-- runs without the context -/
def threadBootstrapInner_w3 : O → M U O O := fun self => do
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
      do_ W "_.run()" [self]
      return W.none) (onAll fun exc => do
      do_ W "_._invoke_excepthook(_)" [self, self]
      return W.none)) (do
    do_ W "_._delete()" [self]
    return ())
/-- stays among the running threads -/
def threadBootstrapInner_w4 : O → M U O O := fun self => do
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
    return ())
/-- stays in `_limbo` -/
def threadBootstrapInner_w5 : O → M U O O := fun self => do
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
/-- takes its own ident and not that of the thread that runs -/
def threadDelete_w1 : O → M U O O := fun self => do
  let active_limbo_lock ← W.call "_active_limbo_lock" []
  withE W active_limbo_lock fun _ => do
    let ident ← W.attr "_ident" self
    do_ W "del _[_]" [(W.glob "_active"), ident]
    return W.none
/-- does not take the lock -/
def threadDelete_w2 : O → M U O O := fun self => do
  let get_ident ← W.call "get_ident()" []
  do_ W "del _[_]" [(W.glob "_active"), get_ident]
  return W.none
/-- waits for ever with a timeout below 0 -/
def threadJoin_w1 : O × Option O → M U O O := fun (self, timeout') => do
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
        let u ← (do
          if W.isNone timeout = false then do
            return ()
          else do
            return ())
        let os_thread_handle ← W.attr "_os_thread_handle" self
        do_ W "_.join(_)" [os_thread_handle, timeout]
        return W.none
/-- waits without the timeout -/
def threadJoin_w2 : O × Option O → M U O O := fun (self, timeout') => do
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
        let u ← (do
          if W.isNone timeout = false then do
            let timeout2 ← W.call "max(_, _)" [timeout, (W.int 0)]
            return ()
          else do
            return ())
        let os_thread_handle ← W.attr "_os_thread_handle" self
        do_ W "_.join(_)" [os_thread_handle, W.none]
        return W.none
/-- does nothing for itself -/
def threadJoin_w3 : O × Option O → M U O O := fun (self, timeout') => do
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
        return W.none
      else do
        let timeout2 ← (do
          if W.isNone timeout = false then do
            W.call "max(_, _)" [timeout, (W.int 0)]
          else do
            return timeout)
        let os_thread_handle ← W.attr "_os_thread_handle" self
        do_ W "_.join(_)" [os_thread_handle, timeout2]
        return W.none
/-- gives what the handle gives -/
def threadJoin_w4 : O × Option O → M U O O := fun (self, timeout') => do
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
        W.call "_.join(_)" [os_thread_handle, timeout2]
/-- answers before `Thread.__init__` was called -/
def threadName_w1 : O → M U O O := fun self => do
  W.attr "_name" self
/-- gives the ident -/
def threadName_w2 : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_ident" self
/-- keeps an object that is no text -/
def threadNameSet_w1 : O × O → M U O O := fun (self, name) => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.setattr "_name" self name
    let get_ident ← W.call "get_ident()" []
    let ident ← W.attr "_ident" self
    let b2 ← W.test "_ == _" [get_ident, ident]
    if b2 = true then do
      do_ W "_._set_os_name()" [self]
      return W.none
    else do
      return W.none
/-- does not tell the system -/
def threadNameSet_w2 : O × O → M U O O := fun (self, name) => do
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
      return W.none
    else do
      return W.none
/-- gives the running thread the name of another -/
def threadNameSet_w3 : O × O → M U O O := fun (self, name) => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    let txt ← W.text name
    W.setattr "_name" self (W.str txt)
    if true = true then do
      do_ W "_._set_os_name()" [self]
      return W.none
    else do
      return W.none
/-- answers before `Thread.__init__` was called -/
def threadIdent_w1 : O → M U O O := fun self => do
  W.attr "_ident" self
/-- gives the number of the system -/
def threadIdent_w2 : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_native_id" self
/-- answers before `Thread.__init__` was called -/
def threadNativeId_w1 : O → M U O O := fun self => do
  W.attr "_native_id" self
/-- gives the ident -/
def threadNativeId_w2 : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    W.attr "_ident" self
/-- says True before the start -/
def threadIsAlive_w1 : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    let os_thread_handle ← W.attr "_os_thread_handle" self
    let is_done ← W.call "_.is_done()" [os_thread_handle]
    let b2 ← W.truth is_done
    return (W.bool !b2)
/-- says the opposite -/
def threadIsAlive_w2 : O → M U O O := fun self => do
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
      W.call "_.is_done()" [os_thread_handle]
/-- answers before `Thread.__init__` was called -/
def threadIsAlive_w3 : O → M U O O := fun self => do
  let started ← W.attr "_started" self
  let is_set ← W.call "_.is_set()" [started]
  let b ← W.truth is_set
  if b = false then do
    return is_set
  else do
    let os_thread_handle ← W.attr "_os_thread_handle" self
    let is_done ← W.call "_.is_done()" [os_thread_handle]
    let b2 ← W.truth is_done
    return (W.bool !b2)
/-- answers before `Thread.__init__` was called -/
def threadDaemon_w1 : O → M U O O := fun self => do
  W.attr "_daemonic" self
/-- gives a bool -/
def threadDaemon_w2 : O → M U O O := fun self => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "AssertionError" [(W.s "Thread.__init__() not called")])
  else do
    let daemonic ← W.attr "_daemonic" self
    let b2 ← W.truth daemonic
    return (W.bool b2)
/-- changes a thread that runs -/
def threadDaemonSet_w1 : O × O → M U O O := fun (self, daemonic) => do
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
      W.setattr "_daemonic" self daemonic
      return W.none
/-- refuses False too where daemon threads are not allowed -/
def threadDaemonSet_w2 : O × O → M U O O := fun (self, daemonic) => do
  let initialized ← W.attr "_initialized" self
  let b ← W.truth initialized
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "Thread.__init__() not called")])
  else do
    let daemon_threads_allowed ← W.call "_daemon_threads_allowed()" []
    let b2 ← W.truth daemon_threads_allowed
    if b2 = false then do
      raise (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this interpreter")])
    else do
      let started ← W.attr "_started" self
      let is_set ← W.call "_.is_set()" [started]
      let b3 ← W.truth is_set
      if b3 = true then do
        raise (W.exc "RuntimeError" [(W.s "cannot set daemon status of active thread")])
      else do
        W.setattr "_daemonic" self daemonic
        return W.none
/-- keeps a bool -/
def threadDaemonSet_w3 : O × O → M U O O := fun (self, daemonic) => do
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
        let b6 ← W.truth daemonic
        W.setattr "_daemonic" self (W.bool b6)
        return W.none
/-- does not ask the property -/
def threadIsDaemon_w1 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isDaemon() is deprecated, get the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.attr "_daemonic" self
/-- gives None -/
def threadIsDaemon_w2 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isDaemon() is deprecated, get the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  let daemon ← W.attr "daemon" self
  return W.none
/-- goes past the checks of the property -/
def threadSetDaemon_w1 : O × O → M U O O := fun (self, daemonic) => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setDaemon() is deprecated, set the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.setattr "_daemonic" self daemonic
  return W.none
/-- always sets True -/
def threadSetDaemon_w2 : O × O → M U O O := fun (self, daemonic) => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setDaemon() is deprecated, set the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.setattr "daemon" self (W.bool true)
  return W.none
/-- does not ask the property -/
def threadGetName_w1 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "getName() is deprecated, get the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.attr "_name" self
/-- gives None -/
def threadGetName_w2 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "getName() is deprecated, get the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  let name ← W.attr "name" self
  return W.none
/-- goes past the property -/
def threadSetName_w1 : O × O → M U O O := fun (self, name) => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setName() is deprecated, set the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.setattr "_name" self name
  return W.none
/-- makes a text of it first -/
def threadSetName_w2 : O × O → M U O O := fun (self, name) => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setName() is deprecated, set the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  let txt ← W.text name
  W.setattr "name" self (W.str txt)
  return W.none
end
end PyLean.CoreLibs.ThreadMod
