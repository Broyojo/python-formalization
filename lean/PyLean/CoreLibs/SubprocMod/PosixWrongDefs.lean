import PyLean.CoreLibs.SubprocMod.Posix

/-! Functions that one could write in place of those of Posix.lean, each with one mistake of meaning. They are refuted in PosixWrong.lean. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- its part `newPipe` -/
def getHandles_w1_newPipe (self : O) (err : O) : M U O (O × O) := do
  let p ← W.call "os.pipe()" []
  let p ← W.pair p
  let z ← W.attr "pipesize" self
  let b ← W.test "_ > _" [z, (W.int 0)]
  if b = false then do
    return p
  else do
    let b ← W.test "hasattr(_, 'F_SETPIPE_SZ')" [(W.glob "fcntl")]
    if b = false then do
      return p
    else do
      let z ← W.attr "pipesize" self
      do_ W "fcntl.fcntl(_, _, _)" [p.2, (W.glob "fcntl.F_SETPIPE_SZ"), z]
      return p
/-- its part `inHandles` -/
def getHandles_w1_inHandles (self : O) (err : O) (x : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      getHandles_w1_newPipe W self err
    else do
      let f ← given W self x
      return (f, W.int (-1))
/-- its part `outHandles` -/
def getHandles_w1_outHandles (self : O) (err : O) (x : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      getHandles_w1_newPipe W self err
    else do
      let f ← given W self x
      return (W.int (-1), f)
/-- its part `errHandles` -/
def getHandles_w1_errHandles (self : O) (err : O) (x : O) (c2pwrite : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      getHandles_w1_newPipe W self err
    else do
      let b ← W.test "_ == _" [x, (W.int (-2))]
      if b = true then do
        let b ← W.test "_ != _" [c2pwrite, (W.int (-1))]
        if b = true then do
          return (W.int (-1), c2pwrite)
        else do
          let f ← W.call "sys.__stdout__.fileno()" []
          return (W.int (-1), f)
      else do
        let f ← given W self x
        return (W.int (-1), f)
/-- does not note a new pipe for the closer -/
def getHandles_w1 : O × O × O × O → M U O O := fun (self, stdin, stdout, stderr) => do
  let c ← W.call "_._on_error_fd_closer()" [self]
  let r ← withE W c fun err => do
    let a1 ← getHandles_w1_inHandles W self err stdin
    let a2 ← getHandles_w1_outHandles W self err stdout
    let a3 ← getHandles_w1_errHandles W self err stderr a2.2
    return (a1, a2, a3)
  return (W.tup [r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2])
/-- gives both ends of the pipe for `stdin` the other way round -/
def getHandles_w2 : O × O × O × O → M U O O := fun (self, stdin, stdout, stderr) => do
  let c ← W.call "_._on_error_fd_closer()" [self]
  let r ← withE W c fun err => do
    let a1 ← inHandles W self err stdin
    let a2 ← outHandles W self err stdout
    let a3 ← errHandles W self err stderr a2.2
    return ((a1.2, a1.1), a2, a3)
  return (W.tup [r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2])
/-- its part `errHandles` -/
def getHandles_w3_errHandles (self : O) (err : O) (x : O) (c2pwrite : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      newPipe W self err
    else do
      let b ← W.test "_ == _" [x, (W.int (-2))]
      if b = true then do
        let b := false
        if b = true then do
          return (W.int (-1), c2pwrite)
        else do
          let f ← W.call "sys.__stdout__.fileno()" []
          return (W.int (-1), f)
      else do
        let f ← given W self x
        return (W.int (-1), f)
/-- takes the parent's `stdout` for STDOUT always -/
def getHandles_w3 : O × O × O × O → M U O O := fun (self, stdin, stdout, stderr) => do
  let c ← W.call "_._on_error_fd_closer()" [self]
  let r ← withE W c fun err => do
    let a1 ← inHandles W self err stdin
    let a2 ← outHandles W self err stdout
    let a3 ← getHandles_w3_errHandles W self err stderr a2.2
    return (a1, a2, a3)
  return (W.tup [r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2])
/-- its part `newPipe` -/
def getHandles_w4_newPipe (self : O) (err : O) : M U O (O × O) := do
  let p ← W.call "os.pipe()" []
  let p ← W.pair p
  do_ W "_.extend(_)" [err, (W.tup [p.1, p.2])]
  let z ← W.attr "pipesize" self
  let b ← W.test "_ > _" [z, (W.int 0)]
  if b = false then do
    return p
  else do
    let b ← W.test "hasattr(_, 'F_SETPIPE_SZ')" [(W.glob "fcntl")]
    if b = false then do
      return p
    else do
      let z ← W.attr "pipesize" self
      do_ W "fcntl.fcntl(_, _, _)" [p.1, (W.glob "fcntl.F_SETPIPE_SZ"), z]
      return p
/-- its part `inHandles` -/
def getHandles_w4_inHandles (self : O) (err : O) (x : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      getHandles_w4_newPipe W self err
    else do
      let f ← given W self x
      return (f, W.int (-1))
/-- its part `outHandles` -/
def getHandles_w4_outHandles (self : O) (err : O) (x : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      getHandles_w4_newPipe W self err
    else do
      let f ← given W self x
      return (W.int (-1), f)
/-- its part `errHandles` -/
def getHandles_w4_errHandles (self : O) (err : O) (x : O) (c2pwrite : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      getHandles_w4_newPipe W self err
    else do
      let b ← W.test "_ == _" [x, (W.int (-2))]
      if b = true then do
        let b ← W.test "_ != _" [c2pwrite, (W.int (-1))]
        if b = true then do
          return (W.int (-1), c2pwrite)
        else do
          let f ← W.call "sys.__stdout__.fileno()" []
          return (W.int (-1), f)
      else do
        let f ← given W self x
        return (W.int (-1), f)
/-- sets the size of the end for reading -/
def getHandles_w4 : O × O × O × O → M U O O := fun (self, stdin, stdout, stderr) => do
  let c ← W.call "_._on_error_fd_closer()" [self]
  let r ← withE W c fun err => do
    let a1 ← getHandles_w4_inHandles W self err stdin
    let a2 ← getHandles_w4_outHandles W self err stdout
    let a3 ← getHandles_w4_errHandles W self err stderr a2.2
    return (a1, a2, a3)
  return (W.tup [r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2])
/-- its part `fileActions` -/
def posixSpawn_w1_fileActions (p2cread : O) (p2cwrite : O) (c2pread : O) (c2pwrite : O) (errread : O) (errwrite : O) (closeFds : O) : M U O (List O) := do
  let l ← eachX (fun l f => do
    let b ← W.test "_ != _" [f, (W.int (-1))]
    if b = false then do
      return l
    else do
      return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSE", f]])) ([] : List O) []
  let l ← eachX (fun l f => do
    let b ← W.test "_ != _" [f.1, (W.int (-1))]
    if b = false then do
      return l
    else do
      return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_DUP2", f.1, W.int f.2]])) [(p2cread, (0 : Int)), (c2pwrite, 1), (errwrite, 2)] l
  let b ← W.truth closeFds
  if b = false then do
    return l
  else do
    return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSEFROM", W.int 3]])
/-- leaves the own ends open in the child, so that it waits for itself -/
def posixSpawn_w1 : O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, env, restore, closeFds, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "{}" []
  signalSet W restore d
  let l ← posixSpawn_w1_fileActions W p2cread p2cwrite c2pread c2pwrite errread errwrite closeFds
  let u ← (do
    if l = [] then do
      return ()
    else do
      do_ W "_[_] = _" [d, (W.s "file_actions"), (W.lst l)]
      return ())
  let p ← W.call "os.posix_spawn(_, _, _, **_)" [executable, args, env, d]
  W.setattr "pid" self p
  W.setattr "_child_created" self (W.bool true)
  do_ W "_._close_pipe_fds(_, _, _, _, _, _)" [self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]
  return ()
/-- its part `fileActions` -/
def posixSpawn_w2_fileActions (p2cread : O) (p2cwrite : O) (c2pread : O) (c2pwrite : O) (errread : O) (errwrite : O) (closeFds : O) : M U O (List O) := do
  let l ← eachX (fun l f => do
    let b ← W.test "_ != _" [f, (W.int (-1))]
    if b = false then do
      return l
    else do
      return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSE", f]])) [p2cwrite, c2pread, errread] []
  let l ← eachX (fun l f => do
    let b ← W.test "_ != _" [f.1, (W.int (-1))]
    if b = false then do
      return l
    else do
      return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_DUP2", f.1, W.int f.2]])) [(p2cread, (0 : Int)), (c2pwrite, 2), (errwrite, 1)] l
  let b ← W.truth closeFds
  if b = false then do
    return l
  else do
    return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSEFROM", W.int 3]])
/-- exchanges the two outputs -/
def posixSpawn_w2 : O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, env, restore, closeFds, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "{}" []
  signalSet W restore d
  let l ← posixSpawn_w2_fileActions W p2cread p2cwrite c2pread c2pwrite errread errwrite closeFds
  let u ← (do
    if l = [] then do
      return ()
    else do
      do_ W "_[_] = _" [d, (W.s "file_actions"), (W.lst l)]
      return ())
  let p ← W.call "os.posix_spawn(_, _, _, **_)" [executable, args, env, d]
  W.setattr "pid" self p
  W.setattr "_child_created" self (W.bool true)
  do_ W "_._close_pipe_fds(_, _, _, _, _, _)" [self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]
  return ()
/-- does not close the child's ends in the parent -/
def posixSpawn_w3 : O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, env, restore, closeFds, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "{}" []
  signalSet W restore d
  let l ← fileActions W p2cread p2cwrite c2pread c2pwrite errread errwrite closeFds
  let u ← (do
    if l = [] then do
      return ()
    else do
      do_ W "_[_] = _" [d, (W.s "file_actions"), (W.lst l)]
      return ())
  let p ← W.call "os.posix_spawn(_, _, _, **_)" [executable, args, env, d]
  W.setattr "pid" self p
  W.setattr "_child_created" self (W.bool true)
  return ()
/-- gives the signal without its sign -/
def handleExit_w1 : O × O × Option O → M U O Unit := fun (self, sts, safe') => do
  let safe := safe'.getD (W.glob "_del_safe")
  let w ← W.call "_.WIFSTOPPED(_)" [safe, sts]
  let b ← W.truth w
  if b = true then do
    let g ← W.call "_.WSTOPSIG(_)" [safe, sts]
    W.setattr "returncode" self g
    return ()
  else do
    let g ← W.call "_.waitstatus_to_exitcode(_)" [safe, sts]
    W.setattr "returncode" self g
    return ()
/-- stores the status as it is -/
def handleExit_w2 : O × O × Option O → M U O Unit := fun (self, sts, safe') => do
  let safe := safe'.getD (W.glob "_del_safe")
  let w ← W.call "_.WIFSTOPPED(_)" [safe, sts]
  let b ← W.truth w
  if b = true then do
    let g ← W.call "_.WSTOPSIG(_)" [safe, sts]
    let g ← W.call "-_" [g]
    W.setattr "returncode" self g
    return ()
  else do
    let g := sts
    W.setattr "returncode" self g
    return ()
/-- its part `askChild` -/
def internalPoll_w1_askChild (self : O) (dead : O) (safe : O) : M U O (Option O) := do
  tryX (do
    let p ← W.attr "pid" self
    let w ← W.attr "WNOHANG" safe
    let p ← W.call "_.waitpid(_, _)" [safe, p, w]
    let p ← W.pair p
    let q ← W.attr "pid" self
    let b ← W.test "_ == _" [p.1, q]
    if b = true then do
      do_ W "_._handle_exitstatus(_)" [self, p.2]
      return none
    else do
      return none) (on W "OSError" fun e => do
    if W.isNone dead = false then do
      W.setattr "returncode" self dead
      return none
    else do
      let x ← W.attr "errno" e
      let y ← W.attr "ECHILD" safe
      let b ← W.test "_ == _" [x, y]
      if b = true then do
        W.setattr "returncode" self (W.int 0)
        return none
      else do
        return none)
/-- does not look at `returncode` again under the lock, so that the status of a reaped child is lost -/
def internalPoll_w1 : O × Option O × Option O → M U O O := fun (self, dead', safe') => do
  let dead := dead'.getD W.none
  let safe := safe'.getD (W.glob "_del_safe")
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    let l ← W.attr "_waitpid_lock" self
    let g ← W.call "_.acquire(_)" [l, (W.bool false)]
    let b ← W.truth g
    if b = false then do
      return W.none
    else do
      let x ← (finallyX (do
        internalPoll_w1_askChild W self dead safe) (do
        let l ← W.attr "_waitpid_lock" self
        do_ W "_.release()" [l]
        return ()))
      if x.isSome = true then do
        return (x.getD W.none)
      else do
        W.attr "returncode" self
/-- keeps the lock -/
def internalPoll_w2 : O × Option O × Option O → M U O O := fun (self, dead', safe') => do
  let dead := dead'.getD W.none
  let safe := safe'.getD (W.glob "_del_safe")
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    let l ← W.attr "_waitpid_lock" self
    let g ← W.call "_.acquire(_)" [l, (W.bool false)]
    let b ← W.truth g
    if b = false then do
      return W.none
    else do
      let x ← (finallyX (do
        askChild W self dead safe) (do
        let l ← W.attr "_waitpid_lock" self
        return ()))
      if x.isSome = true then do
        return (x.getD W.none)
      else do
        W.attr "returncode" self
/-- its part `askChild` -/
def internalPoll_w3_askChild (self : O) (dead : O) (safe : O) : M U O (Option O) := do
  tryX (do
    let r ← W.attr "returncode" self
    if W.isNone r = false then do
      let r ← W.attr "returncode" self
      return some r
    else do
      let p ← W.attr "pid" self
      let w ← W.attr "WNOHANG" safe
      let p ← W.call "_.waitpid(_, _)" [safe, p, w]
      let p ← W.pair p
      let q ← W.attr "pid" self
      let b ← W.test "_ == _" [p.1, q]
      if b = true then do
        do_ W "_._handle_exitstatus(_)" [self, p.2]
        return none
      else do
        return none) (on W "OSError" fun e => do
    if W.isNone dead = false then do
      W.setattr "returncode" self dead
      return none
    else do
      let x ← W.attr "errno" e
      let y ← W.attr "ECHILD" safe
      let b := true
      if b = true then do
        W.setattr "returncode" self (W.int 0)
        return none
      else do
        return none)
/-- takes each error for the end of the child -/
def internalPoll_w3 : O × Option O × Option O → M U O O := fun (self, dead', safe') => do
  let dead := dead'.getD W.none
  let safe := safe'.getD (W.glob "_del_safe")
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    let l ← W.attr "_waitpid_lock" self
    let g ← W.call "_.acquire(_)" [l, (W.bool false)]
    let b ← W.truth g
    if b = false then do
      return W.none
    else do
      let x ← (finallyX (do
        internalPoll_w3_askChild W self dead safe) (do
        let l ← W.attr "_waitpid_lock" self
        do_ W "_.release()" [l]
        return ()))
      if x.isSome = true then do
        return (x.getD W.none)
      else do
        W.attr "returncode" self
/-- lets the ChildProcessError go on -/
def tryWait_w1 : O × O → M U O O := fun (self, flags) => do
  let r ← (tryX (do
    let p ← W.attr "pid" self
    let p ← W.call "os.waitpid(_, _)" [p, flags]
    W.pair p) (on W "ProcessLookupError" fun e => do
    let p ← W.attr "pid" self
    return (p, (W.int 0))))
  return (W.tup [r.1, r.2])
/-- gives 0 as the pid, so that one waits for ever -/
def tryWait_w2 : O × O → M U O O := fun (self, flags) => do
  let r ← (tryX (do
    let p ← W.attr "pid" self
    let p ← W.call "os.waitpid(_, _)" [p, flags]
    W.pair p) (on W "ChildProcessError" fun e => do
    let p ← W.attr "pid" self
    return ((W.int 0), (W.int 0))))
  return (W.tup [r.1, r.2])
/-- leaves the descriptor open -/
def waitPidfd_w1 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let v ← W.call "_CAN_USE_PIDFD_OPEN" []
  let b ← W.truth v
  if b = false then do
    return (W.bool false)
  else do
    let f ← (tryX (do
      let p ← W.attr "pid" self
      let f ← W.call "os.pidfd_open(_, _)" [p, (W.int 0)]
      return some f) (on W "OSError" fun e => do
      return none))
    if f.isNone = true then do
      return (W.bool false)
    else do
      finallyX (do
        let b ← pollPid W n self timeout (f.getD W.none)
        return (W.bool b)) (do
        return ())
/-- its part `pollPid` -/
def waitPidfd_w2_pollPid (n : Nat) (self : O) (timeout : O) (fd : O) : M U O Bool := do
  let q ← W.call "select.poll()" []
  do_ W "_.register(_, _)" [q, fd, (W.glob "select.POLLIN")]
  let t ← W.call "_time()" []
  let endtime ← W.call "_ + _" [t, timeout]
  let r ← whileX W (fun u => do
    let d ← slice W endtime
    let d ← W.call "_ * _" [d, (W.int 1000)]
    let v ← W.call "_.poll(_)" [q, d]
    let b ← W.truth v
    if b = true then do
      return .inr true
    else do
      let b ← timeUp W endtime
      if b = true then do
        return .inr false
      else do
        return .inl ()) n ()
  return r
/-- gives False in place of the TimeoutExpired -/
def waitPidfd_w2 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let v ← W.call "_CAN_USE_PIDFD_OPEN" []
  let b ← W.truth v
  if b = false then do
    return (W.bool false)
  else do
    let f ← (tryX (do
      let p ← W.attr "pid" self
      let f ← W.call "os.pidfd_open(_, _)" [p, (W.int 0)]
      return some f) (on W "OSError" fun e => do
      return none))
    if f.isNone = true then do
      return (W.bool false)
    else do
      finallyX (do
        let b ← waitPidfd_w2_pollPid W n self timeout (f.getD W.none)
        return (W.bool b)) (do
        do_ W "os.close(_)" [(f.getD W.none)]
        return ())
/-- its part `pollPid` -/
def waitPidfd_w3_pollPid (n : Nat) (self : O) (timeout : O) (fd : O) : M U O Bool := do
  let q ← W.call "select.poll()" []
  do_ W "_.register(_, _)" [q, fd, (W.glob "select.POLLIN")]
  let t ← W.call "_time()" []
  let endtime ← W.call "_ + _" [t, timeout]
  let r ← whileX W (fun u => do
    let d ← slice W endtime
    let v ← W.call "_.poll(_)" [q, d]
    let b ← W.truth v
    if b = true then do
      return .inr true
    else do
      let b ← timeUp W endtime
      if b = true then do
        let x ← expired W self timeout
        return .inr x
      else do
        return .inl ()) n ()
  return r
/-- waits seconds as milliseconds -/
def waitPidfd_w3 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let v ← W.call "_CAN_USE_PIDFD_OPEN" []
  let b ← W.truth v
  if b = false then do
    return (W.bool false)
  else do
    let f ← (tryX (do
      let p ← W.attr "pid" self
      let f ← W.call "os.pidfd_open(_, _)" [p, (W.int 0)]
      return some f) (on W "OSError" fun e => do
      return none))
    if f.isNone = true then do
      return (W.bool false)
    else do
      finallyX (do
        let b ← waitPidfd_w3_pollPid W n self timeout (f.getD W.none)
        return (W.bool b)) (do
        do_ W "os.close(_)" [(f.getD W.none)]
        return ())
/-- leaves the queue open -/
def waitKqueue_w1 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let v ← W.call "_CAN_USE_KQUEUE" []
  let b ← W.truth v
  if b = false then do
    return (W.bool false)
  else do
    let f ← (tryX (do
      let f ← W.call "select.kqueue()" []
      return some f) (on W "OSError" fun e => do
      return none))
    if f.isNone = true then do
      return (W.bool false)
    else do
      finallyX (do
        let b ← queuePid W n self timeout (f.getD W.none)
        return (W.bool b)) (do
        return ())
/-- its part `queuePid` -/
def waitKqueue_w2_queuePid (n : Nat) (self : O) (timeout : O) (kq : O) : M U O Bool := do
  let p ← W.attr "pid" self
  let f ← W.call "_ | _" [(W.glob "select.KQ_EV_ADD"), (W.glob "select.KQ_EV_ONESHOT")]
  let v ← W.call "select.kevent(_, filter=_, flags=_, fflags=_)" [p, (W.glob "select.KQ_FILTER_PROC"), f, (W.glob "select.KQ_NOTE_EXIT")]
  let t ← W.call "_time()" []
  let endtime ← W.call "_ + _" [t, timeout]
  let r ← whileX W (fun l => do
    let d ← W.call "_deadline_remaining(_)" [endtime]
    let d ← W.call "min(_, _)" [d, (W.glob "_MAXIMUM_WAIT_TIMEOUT")]
    let v ← askQueue W kq l d
    if v.isNone = true then do
      return .inr false
    else do
      let b ← W.truth (v.getD W.none)
      if b = true then do
        return .inr true
      else do
        let b ← timeUp W endtime
        if b = true then do
          let x ← expired W self timeout
          return .inr x
        else do
          return .inl l) n (W.lst [v])
  return r
/-- adds the event again with each slice -/
def waitKqueue_w2 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let v ← W.call "_CAN_USE_KQUEUE" []
  let b ← W.truth v
  if b = false then do
    return (W.bool false)
  else do
    let f ← (tryX (do
      let f ← W.call "select.kqueue()" []
      return some f) (on W "OSError" fun e => do
      return none))
    if f.isNone = true then do
      return (W.bool false)
    else do
      finallyX (do
        let b ← waitKqueue_w2_queuePid W n self timeout (f.getD W.none)
        return (W.bool b)) (do
        do_ W "_.close()" [(f.getD W.none)]
        return ())
/-- its part `queuePid` -/
def waitKqueue_w3_queuePid (n : Nat) (self : O) (timeout : O) (kq : O) : M U O Bool := do
  let p ← W.attr "pid" self
  let f ← W.call "_ | _" [(W.glob "select.KQ_EV_ADD"), (W.glob "select.KQ_EV_ONESHOT")]
  let v ← W.call "select.kevent(_, filter=_, flags=_, fflags=_)" [p, (W.glob "select.KQ_FILTER_PROC"), f, (W.glob "select.KQ_NOTE_EXIT")]
  let t ← W.call "_time()" []
  let endtime ← W.call "_ + _" [t, timeout]
  let r ← whileX W (fun l => do
    let d ← W.call "_deadline_remaining(_)" [endtime]
    let d ← W.call "min(_, _)" [d, (W.glob "_MAXIMUM_WAIT_TIMEOUT")]
    let v ← askQueue W kq l d
    if v.isNone = true then do
      return .inr true
    else do
      let b ← W.truth (v.getD W.none)
      if b = true then do
        return .inr true
      else do
        let b ← timeUp W endtime
        if b = true then do
          let x ← expired W self timeout
          return .inr x
        else do
          return .inl W.none) n (W.lst [v])
  return r
/-- takes an error of `control` for the end of the process -/
def waitKqueue_w3 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let v ← W.call "_CAN_USE_KQUEUE" []
  let b ← W.truth v
  if b = false then do
    return (W.bool false)
  else do
    let f ← (tryX (do
      let f ← W.call "select.kqueue()" []
      return some f) (on W "OSError" fun e => do
      return none))
    if f.isNone = true then do
      return (W.bool false)
    else do
      finallyX (do
        let b ← waitKqueue_w3_queuePid W n self timeout (f.getD W.none)
        return (W.bool b)) (do
        do_ W "_.close()" [(f.getD W.none)]
        return ())
/-- its part `busy` -/
def waitInner_w1_busy (n : Nat) (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let u ← whileX W (fun d => do
    let b ← lockedTry W self
    if b = true then do
      return .inr ()
    else do
      let r ← W.call "_deadline_remaining(_)" [endtime]
      let b := false
      if b = true then do
        let x ← expired W self timeout
        return .inr ()
      else do
        let d ← W.call "_ * _" [d, (W.int 2)]
        let d ← W.call "min(_, _, _)" [d, r, (W.glob "0.05")]
        do_ W "time.sleep(_)" [d]
        return .inl d) n (W.glob "0.0005")
  return ()
/-- blames a stopped clock: never raises the TimeoutExpired -/
def waitInner_w1 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    if W.isNone timeout = true then do
      forever W n self
      W.attr "returncode" self
    else do
      let b ← W.test "_ < _" [timeout, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return W.none
      else do
        let t ← W.call "_time()" []
        let e2 ← W.call "_ + _" [t, timeout]
        let b ← gone W self timeout
        let x ← (do
          if b = false then do
            return (e2, false)
          else do
            afterGone W self t e2)
        if x.2 = true then do
          return x.1
        else do
          waitInner_w1_busy W n self timeout x.1
          W.attr "returncode" self
/-- its part `afterGone` -/
def waitInner_w2_afterGone (self : O) (started : O) (endtime : O) : M U O (O × Bool) := do
  let l ← W.attr "_waitpid_lock" self
  let r ← withE W l fun _x => do
    let r ← W.attr "returncode" self
    if W.isNone r = false then do
      let r ← W.attr "returncode" self
      return (r, true)
    else do
      let b ← reap W self (W.int 0) true
      if b = true then do
        let r ← W.attr "returncode" self
        return (r, true)
      else do
        let t ← W.call "_time()" []
        let d ← W.call "_ - _" [t, started]
        let d ← W.call "_ -= _" [endtime, d]
        return (d, false)
  return r
/-- its part `lockedTry` -/
def waitInner_w2_lockedTry (self : O) : M U O Bool := do
  let l ← W.attr "_waitpid_lock" self
  let g ← W.call "_.acquire(_)" [l, (W.bool false)]
  let b ← W.truth g
  if b = false then do
    return false
  else do
    finallyX (do
      let r ← W.attr "returncode" self
      if W.isNone r = false then do
        return true
      else do
        reap W self (W.int 0) true) (do
      let l ← W.attr "_waitpid_lock" self
      do_ W "_.release()" [l]
      return ())
/-- its part `busy` -/
def waitInner_w2_busy (n : Nat) (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let u ← whileX W (fun d => do
    let b ← waitInner_w2_lockedTry W self
    if b = true then do
      return .inr ()
    else do
      let r ← W.call "_deadline_remaining(_)" [endtime]
      let b ← W.test "_ <= _" [r, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return .inr ()
      else do
        let d ← W.call "_ * _" [d, (W.int 2)]
        let d ← W.call "min(_, _, _)" [d, r, (W.glob "0.05")]
        do_ W "time.sleep(_)" [d]
        return .inl d) n (W.glob "0.0005")
  return ()
/-- waits without WNOHANG although there is a timeout -/
def waitInner_w2 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    if W.isNone timeout = true then do
      forever W n self
      W.attr "returncode" self
    else do
      let b ← W.test "_ < _" [timeout, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return W.none
      else do
        let t ← W.call "_time()" []
        let e2 ← W.call "_ + _" [t, timeout]
        let b ← gone W self timeout
        let x ← (do
          if b = false then do
            return (e2, false)
          else do
            waitInner_w2_afterGone W self t e2)
        if x.2 = true then do
          return x.1
        else do
          waitInner_w2_busy W n self timeout x.1
          W.attr "returncode" self
/-- its part `lockedTry` -/
def waitInner_w3_lockedTry (self : O) : M U O Bool := do
  let l ← W.attr "_waitpid_lock" self
  let g ← W.call "_.acquire(_)" [l, (W.bool false)]
  let b ← W.truth g
  if b = false then do
    return false
  else do
    finallyX (do
      reap W self (W.glob "os.WNOHANG") true) (do
      let l ← W.attr "_waitpid_lock" self
      do_ W "_.release()" [l]
      return ())
/-- its part `busy` -/
def waitInner_w3_busy (n : Nat) (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let u ← whileX W (fun d => do
    let b ← waitInner_w3_lockedTry W self
    if b = true then do
      return .inr ()
    else do
      let r ← W.call "_deadline_remaining(_)" [endtime]
      let b ← W.test "_ <= _" [r, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return .inr ()
      else do
        let d ← W.call "_ * _" [d, (W.int 2)]
        let d ← W.call "min(_, _, _)" [d, r, (W.glob "0.05")]
        do_ W "time.sleep(_)" [d]
        return .inl d) n (W.glob "0.0005")
  return ()
/-- does not look at `returncode` again under the lock, and reaps a child that another thread has reaped -/
def waitInner_w3 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    if W.isNone timeout = true then do
      forever W n self
      W.attr "returncode" self
    else do
      let b ← W.test "_ < _" [timeout, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return W.none
      else do
        let t ← W.call "_time()" []
        let e2 ← W.call "_ + _" [t, timeout]
        let b ← gone W self timeout
        let x ← (do
          if b = false then do
            return (e2, false)
          else do
            afterGone W self t e2)
        if x.2 = true then do
          return x.1
        else do
          waitInner_w3_busy W n self timeout x.1
          W.attr "returncode" self
/-- its part `lockedTry` -/
def waitInner_w4_lockedTry (self : O) : M U O Bool := do
  let l ← W.attr "_waitpid_lock" self
  let g ← W.call "_.acquire(_)" [l, (W.bool false)]
  let b ← W.truth g
  if b = false then do
    return false
  else do
    finallyX (do
      let r ← W.attr "returncode" self
      if W.isNone r = false then do
        return true
      else do
        reap W self (W.glob "os.WNOHANG") true) (do
      let l ← W.attr "_waitpid_lock" self
      return ())
/-- its part `busy` -/
def waitInner_w4_busy (n : Nat) (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let u ← whileX W (fun d => do
    let b ← waitInner_w4_lockedTry W self
    if b = true then do
      return .inr ()
    else do
      let r ← W.call "_deadline_remaining(_)" [endtime]
      let b ← W.test "_ <= _" [r, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return .inr ()
      else do
        let d ← W.call "_ * _" [d, (W.int 2)]
        let d ← W.call "min(_, _, _)" [d, r, (W.glob "0.05")]
        do_ W "time.sleep(_)" [d]
        return .inl d) n (W.glob "0.0005")
  return ()
/-- keeps the lock after a try -/
def waitInner_w4 (n : Nat) : O × O → M U O O := fun (self, timeout) => do
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    W.attr "returncode" self
  else do
    if W.isNone timeout = true then do
      forever W n self
      W.attr "returncode" self
    else do
      let b ← W.test "_ < _" [timeout, (W.int 0)]
      if b = true then do
        let x ← expired W self timeout
        return W.none
      else do
        let t ← W.call "_time()" []
        let e2 ← W.call "_ + _" [t, timeout]
        let b ← gone W self timeout
        let x ← (do
          if b = false then do
            return (e2, false)
          else do
            afterGone W self t e2)
        if x.2 = true then do
          return x.1
        else do
          waitInner_w4_busy W n self timeout x.1
          W.attr "returncode" self
/-- its part `buffers` -/
def popenTalk_w1_buffers (self : O) : M U O Unit := do
  let d ← W.call "{}" []
  W.setattr "_fileobj2output" self d
  newBuffer W self ("stdout")
  newBuffer W self ("stderr")
  return ()
/-- begins with new lists at each call, so that a second call loses what the first has read -/
def popenTalk_w1 : O × O × O × O → M U O O := fun (self, input, endtime, timeout) => do
  begin W self input
  popenTalk_w1_buffers W self
  let o ← bufferOf W self ("stdout")
  let x ← bufferOf W self ("stderr")
  do_ W "_._save_input(_)" [self, input]
  let i ← W.attr "_input" self
  let view ← W.call "_make_input_view(_)" [i]
  let off ← (do
    let i ← W.attr "_input" self
    let b ← W.truth i
    if b = true then do
      W.attr "_input_offset" self
    else do
      return (W.int 0))
  let q ← W.call "_PopenSelector()" []
  let c ← withE W q fun z => do
    exchange W self z view off endtime
  let b ← W.truth c
  if b = false then do
    do_ W "_._check_timeout(_, _, _, _, skip_check_and_raise=_)" [self, endtime, timeout, o, x, (W.bool true)]
    fail W "RuntimeError" (cs "_check_timeout(..., skip_check_and_raise=True) failed to raise TimeoutExpired.")
  else do
    waitRest W self endtime timeout
    let o ← joinAll W o
    let x ← joinAll W x
    let t ← W.attr "text_mode" self
    let b ← W.truth t
    if b = false then do
      return (W.tup [o, x])
    else do
      let o ← toText W self o ("stdout")
      let x ← toText W self x ("stderr")
      return (W.tup [o, x])
/-- sends the input from its beginning after a timeout -/
def popenTalk_w2 : O × O × O × O → M U O O := fun (self, input, endtime, timeout) => do
  begin W self input
  buffers W self
  let o ← bufferOf W self ("stdout")
  let x ← bufferOf W self ("stderr")
  do_ W "_._save_input(_)" [self, input]
  let i ← W.attr "_input" self
  let view ← W.call "_make_input_view(_)" [i]
  let off ← (do
    let i ← W.attr "_input" self
    let b ← W.truth i
    if b = true then do
      return (W.int 0)
    else do
      return (W.int 0))
  let q ← W.call "_PopenSelector()" []
  let c ← withE W q fun z => do
    exchange W self z view off endtime
  let b ← W.truth c
  if b = false then do
    do_ W "_._check_timeout(_, _, _, _, skip_check_and_raise=_)" [self, endtime, timeout, o, x, (W.bool true)]
    fail W "RuntimeError" (cs "_check_timeout(..., skip_check_and_raise=True) failed to raise TimeoutExpired.")
  else do
    waitRest W self endtime timeout
    let o ← joinAll W o
    let x ← joinAll W x
    let t ← W.attr "text_mode" self
    let b ← W.truth t
    if b = false then do
      return (W.tup [o, x])
    else do
      let o ← toText W self o ("stdout")
      let x ← toText W self x ("stderr")
      return (W.tup [o, x])
/-- its part `exchange` -/
def popenTalk_w3_exchange (self : O) (q : O) (view : O) (off : O) (endtime : O) : M U O O := do
  let b ← open_ W self ("stdin")
  let i ← (do
    if b = false then do
      return ()
    else do
      let i ← W.attr "_input" self
      let b ← W.truth i
      if b = false then do
        return ()
      else do
        let f ← W.attr "stdin" self
        do_ W "_.register(_, _)" [q, f, (W.glob "selectors.EVENT_WRITE")]
        return ())
  register W self q ("stdout")
  register W self q ("stderr")
  let f ← writable W self
  let d ← W.attr "_fileobj2output" self
  let r ← W.call "_communicate_io_posix(_, _, _, _, _, _, close_on_eof=_)" [q, f, view, off, d, endtime, (W.bool true)]
  let r ← W.pair r
  let i ← W.attr "_input" self
  let b ← W.truth i
  if b = false then do
    return r.2
  else do
    return r.2
/-- does not keep the offset -/
def popenTalk_w3 : O × O × O × O → M U O O := fun (self, input, endtime, timeout) => do
  begin W self input
  buffers W self
  let o ← bufferOf W self ("stdout")
  let x ← bufferOf W self ("stderr")
  do_ W "_._save_input(_)" [self, input]
  let i ← W.attr "_input" self
  let view ← W.call "_make_input_view(_)" [i]
  let off ← (do
    let i ← W.attr "_input" self
    let b ← W.truth i
    if b = true then do
      W.attr "_input_offset" self
    else do
      return (W.int 0))
  let q ← W.call "_PopenSelector()" []
  let c ← withE W q fun z => do
    popenTalk_w3_exchange W self z view off endtime
  let b ← W.truth c
  if b = false then do
    do_ W "_._check_timeout(_, _, _, _, skip_check_and_raise=_)" [self, endtime, timeout, o, x, (W.bool true)]
    fail W "RuntimeError" (cs "_check_timeout(..., skip_check_and_raise=True) failed to raise TimeoutExpired.")
  else do
    waitRest W self endtime timeout
    let o ← joinAll W o
    let x ← joinAll W x
    let t ← W.attr "text_mode" self
    let b ← W.truth t
    if b = false then do
      return (W.tup [o, x])
    else do
      let o ← toText W self o ("stdout")
      let x ← toText W self x ("stderr")
      return (W.tup [o, x])
/-- gives what it has as if it were all when the time is over -/
def popenTalk_w4 : O × O × O × O → M U O O := fun (self, input, endtime, timeout) => do
  begin W self input
  buffers W self
  let o ← bufferOf W self ("stdout")
  let x ← bufferOf W self ("stderr")
  do_ W "_._save_input(_)" [self, input]
  let i ← W.attr "_input" self
  let view ← W.call "_make_input_view(_)" [i]
  let off ← (do
    let i ← W.attr "_input" self
    let b ← W.truth i
    if b = true then do
      W.attr "_input_offset" self
    else do
      return (W.int 0))
  let q ← W.call "_PopenSelector()" []
  let c ← withE W q fun z => do
    exchange W self z view off endtime
  let b ← W.truth c
  if b = false then do
    return (W.tup [o, x])
  else do
    waitRest W self endtime timeout
    let o ← joinAll W o
    let x ← joinAll W x
    let t ← W.attr "text_mode" self
    let b ← W.truth t
    if b = false then do
      return (W.tup [o, x])
    else do
      let o ← toText W self o ("stdout")
      let x ← toText W self x ("stderr")
      return (W.tup [o, x])
/-- its part `begin` -/
def popenTalk_w5_begin (self : O) (input : O) : M U O Unit := do
  let f ← W.attr "stdin" self
  let b ← W.truth f
  if b = false then do
    return ()
  else do
    let c ← W.attr "_communication_started" self
    let b ← W.truth c
    if b = true then do
      return ()
    else do
      let f ← W.attr "stdin" self
      do_ W "_flush_stdin(_)" [f]
      closeQuiet2 W self
      return ()
/-- closes `stdin` before the input is sent -/
def popenTalk_w5 : O × O × O × O → M U O O := fun (self, input, endtime, timeout) => do
  popenTalk_w5_begin W self input
  buffers W self
  let o ← bufferOf W self ("stdout")
  let x ← bufferOf W self ("stderr")
  do_ W "_._save_input(_)" [self, input]
  let i ← W.attr "_input" self
  let view ← W.call "_make_input_view(_)" [i]
  let off ← (do
    let i ← W.attr "_input" self
    let b ← W.truth i
    if b = true then do
      W.attr "_input_offset" self
    else do
      return (W.int 0))
  let q ← W.call "_PopenSelector()" []
  let c ← withE W q fun z => do
    exchange W self z view off endtime
  let b ← W.truth c
  if b = false then do
    do_ W "_._check_timeout(_, _, _, _, skip_check_and_raise=_)" [self, endtime, timeout, o, x, (W.bool true)]
    fail W "RuntimeError" (cs "_check_timeout(..., skip_check_and_raise=True) failed to raise TimeoutExpired.")
  else do
    waitRest W self endtime timeout
    let o ← joinAll W o
    let x ← joinAll W x
    let t ← W.attr "text_mode" self
    let b ← W.truth t
    if b = false then do
      return (W.tup [o, x])
    else do
      let o ← toText W self o ("stdout")
      let x ← toText W self x ("stderr")
      return (W.tup [o, x])
/-- takes the input of a second call -/
def saveInput_w1 : O × O → M U O Unit := fun (self, input) => do
  let f ← W.attr "stdin" self
  let b ← W.truth f
  if b = false then do
    return ()
  else do
    let i ← W.attr "_input" self
    if false = true then do
      return ()
    else do
      W.setattr "_input_offset" self (W.int 0)
      W.setattr "_input" self input
      if W.isNone input = true then do
        return ()
      else do
        let t ← W.attr "text_mode" self
        let b ← W.truth t
        if b = false then do
          return ()
        else do
          let i ← W.attr "_input" self
          let f ← W.attr "stdin" self
          let e ← W.attr "encoding" f
          let f ← W.attr "stdin" self
          let r ← W.attr "errors" f
          let i ← W.call "_.encode(_, _)" [i, e, r]
          W.setattr "_input" self i
          return ()
/-- keeps the text as it is -/
def saveInput_w2 : O × O → M U O Unit := fun (self, input) => do
  let f ← W.attr "stdin" self
  let b ← W.truth f
  if b = false then do
    return ()
  else do
    let i ← W.attr "_input" self
    if W.isNone i = false then do
      return ()
    else do
      W.setattr "_input_offset" self (W.int 0)
      W.setattr "_input" self input
      if W.isNone input = true then do
        return ()
      else do
        let t ← W.attr "text_mode" self
        let b ← W.truth t
        if b = false then do
          return ()
        else do
          let i ← W.attr "_input" self
          let f ← W.attr "stdin" self
          let e ← W.attr "encoding" f
          let f ← W.attr "stdin" self
          let r ← W.attr "errors" f
          let i ← W.call "_.encode(_, _)" [i, e, r]
          return ()
/-- encodes with the text mode's name for the errors only -/
def saveInput_w3 : O × O → M U O Unit := fun (self, input) => do
  let f ← W.attr "stdin" self
  let b ← W.truth f
  if b = false then do
    return ()
  else do
    let i ← W.attr "_input" self
    if W.isNone i = false then do
      return ()
    else do
      W.setattr "_input_offset" self (W.int 0)
      W.setattr "_input" self input
      if W.isNone input = true then do
        return ()
      else do
        let t ← W.attr "text_mode" self
        let b ← W.truth t
        if b = false then do
          return ()
        else do
          let i ← W.attr "_input" self
          let f ← W.attr "stdin" self
          let e ← W.attr "encoding" f
          let f ← W.attr "stdin" self
          let r ← W.attr "errors" f
          let i ← W.call "_.encode(_, _)" [i, r, e]
          W.setattr "_input" self i
          return ()
/-- signals without asking whether the child has ended -/
def sendSignal_w1 : O × O → M U O Unit := fun (self, sig) => do
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    return ()
  else do
    tryX (do
      let p ← W.attr "pid" self
      do_ W "os.kill(_, _)" [p, sig]
      return ()) (on W "ProcessLookupError" fun e => do
      return ())
/-- signals a pid that may be that of another process by now -/
def sendSignal_w2 : O × O → M U O Unit := fun (self, sig) => do
  do_ W "_.poll()" [self]
  let r ← W.attr "returncode" self
  if false = true then do
    return ()
  else do
    tryX (do
      let p ← W.attr "pid" self
      do_ W "os.kill(_, _)" [p, sig]
      return ()) (on W "ProcessLookupError" fun e => do
      return ())
/-- lets the ProcessLookupError go on -/
def sendSignal_w3 : O × O → M U O Unit := fun (self, sig) => do
  do_ W "_.poll()" [self]
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    return ()
  else do
    tryX (do
      let p ← W.attr "pid" self
      do_ W "os.kill(_, _)" [p, sig]
      return ()) (on W "ChildProcessError" fun e => do
      return ())
/-- kills it -/
def terminate_w1 : O → M U O Unit := fun self => do
  do_ W "_.send_signal(_)" [self, (W.glob "signal.SIGKILL")]
  return ()
/-- does not poll first -/
def terminate_w2 : O → M U O Unit := fun self => do
  do_ W "os.kill(_, _)" [self, (W.glob "signal.SIGTERM")]
  return ()
/-- asks it to end -/
def killIt_w1 : O → M U O Unit := fun self => do
  do_ W "_.send_signal(_)" [self, (W.glob "signal.SIGTERM")]
  return ()
/-- does not poll first -/
def killIt_w2 : O → M U O Unit := fun self => do
  do_ W "os.kill(_, _)" [self, (W.glob "signal.SIGKILL")]
  return ()
end
end PyLean.CoreLibs.SubprocMod
