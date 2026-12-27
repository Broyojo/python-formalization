import PyLean.CoreLibs.SubprocMod.Base

/-! Lib/subprocess.py:1888-2509, CPython 3.15.2: the POSIX half of `Popen` without `_execute_child`, over the world of steps -/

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

/-- `os.pipe()`, unpacked into two; both ends are given to the list of those to close after an error. If `pipesize` is over 0 and `fcntl` has F_SETPIPE_SZ, the size of the end for writing is set to it. -/
def newPipe (self : O) (err : O) : M U O (O × O) := do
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
      do_ W "fcntl.fcntl(_, _, _)" [p.2, (W.glob "fcntl.F_SETPIPE_SZ"), z]
      return p
/-- DEVNULL is `_get_devnull()`, an int is itself, and of anything else `fileno()` is asked. -/
def given (self : O) (x : O) : M U O O := do
  let b ← W.test "_ == _" [x, (W.int (-3))]
  if b = true then do
    W.call "_._get_devnull()" [self]
  else do
    let b ← W.test "isinstance(_, int)" [x]
    if b = true then do
      return x
    else do
      W.call "_.fileno()" [x]
/-- For `stdin`: -1 and -1 for None; the two ends of a new pipe for PIPE; else what was given, and -1 -/
def inHandles (self : O) (err : O) (x : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      newPipe W self err
    else do
      let f ← given W self x
      return (f, W.int (-1))
/-- For `stdout`: -1 and -1 for None; the two ends of a new pipe for PIPE; else -1 and what was given -/
def outHandles (self : O) (err : O) (x : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      newPipe W self err
    else do
      let f ← given W self x
      return (W.int (-1), f)
/-- For `stderr`: as for `stdout`, and STDOUT is the child's end of `stdout`, or `sys.__stdout__.fileno()` if that is -1. -/
def errHandles (self : O) (err : O) (x : O) (c2pwrite : O) : M U O (O × O) := do
  if W.isNone x = true then do
    return (W.int (-1), W.int (-1))
  else do
    let b ← W.test "_ == _" [x, (W.int (-1))]
    if b = true then do
      newPipe W self err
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
/-- Lib/subprocess.py:1888-1949 -/
def getHandles : O × O × O × O → M U O O := fun (self, stdin, stdout, stderr) => do
  let c ← W.call "_._on_error_fd_closer()" [self]
  let r ← withE W c fun err => do
    let a1 ← inHandles W self err stdin
    let a2 ← outHandles W self err stdout
    let a3 ← errHandles W self err stderr a2.2
    return (a1, a2, a3)
  return (W.tup [r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2])
/-- If `restore_signals` is true: of SIGPIPE, SIGXFZ and SIGXFSZ those that `signal` has are the list `setsigdef`. -/
def signalSet (restore : O) (kwargs : O) : M U O Unit := do
  let b ← W.truth restore
  if b = false then do
    return ()
  else do
    let l ← eachX (fun l x => do
      let v ← W.call "getattr(_, _, _)" [(W.glob "signal"), (W.s x), W.none]
      if W.isNone v = true then do
        return l
      else do
        return (l ++ [v])) ["SIGPIPE", "SIGXFZ", "SIGXFSZ"] []
    do_ W "_[_] = _" [kwargs, (W.s "setsigdef"), (W.lst l)]
    return ()
/-- The own ends that are not -1 are closed; the child's ends that are not -1 become 0, 1 and 2; and if `close_fds` is true, everything from 3 on is closed. -/
def fileActions (p2cread : O) (p2cwrite : O) (c2pread : O) (c2pwrite : O) (errread : O) (errwrite : O) (closeFds : O) : M U O (List O) := do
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
      return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_DUP2", f.1, W.int f.2]])) [(p2cread, (0 : Int)), (c2pwrite, 1), (errwrite, 2)] l
  let b ← W.truth closeFds
  if b = false then do
    return l
  else do
    return (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSEFROM", W.int 3]])
/-- Lib/subprocess.py:1952-1990 -/
def posixSpawn : O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, env, restore, closeFds, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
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
  do_ W "_._close_pipe_fds(_, _, _, _, _, _)" [self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]
  return ()
/-- Lib/subprocess.py:2162-2169 -/
def handleExit : O × O × Option O → M U O Unit := fun (self, sts, safe') => do
  let safe := safe'.getD (W.glob "_del_safe")
  let w ← W.call "_.WIFSTOPPED(_)" [safe, sts]
  let b ← W.truth w
  if b = true then do
    let g ← W.call "_.WSTOPSIG(_)" [safe, sts]
    let g ← W.call "-_" [g]
    W.setattr "returncode" self g
    return ()
  else do
    let g ← W.call "_.waitstatus_to_exitcode(_)" [safe, sts]
    W.setattr "returncode" self g
    return ()
/-- If `returncode` is not None now, it is the result at once. Else `waitpid` for the pid with WNOHANG; if the pid that it gives is equal to `pid`, `_handle_exitstatus` gets the status. After an OSError of this `returncode` becomes `_deadstate` if that is not None, else 0 if the `errno` is equal to ECHILD. -/
def askChild (self : O) (dead : O) (safe : O) : M U O (Option O) := do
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
      let b ← W.test "_ == _" [x, y]
      if b = true then do
        W.setattr "returncode" self (W.int 0)
        return none
      else do
        return none)
/-- Lib/subprocess.py:2171-2202 -/
def internalPoll : O × Option O × Option O → M U O O := fun (self, dead', safe') => do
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
        do_ W "_.release()" [l]
        return ()))
      if x.isSome = true then do
        return (x.getD W.none)
      else do
        W.attr "returncode" self
/-- Lib/subprocess.py:2205-2215 -/
def tryWait : O × O → M U O O := fun (self, flags) => do
  let r ← (tryX (do
    let p ← W.attr "pid" self
    let p ← W.call "os.waitpid(_, _)" [p, flags]
    W.pair p) (on W "ChildProcessError" fun e => do
    let p ← W.attr "pid" self
    return (p, (W.int 0))))
  return (W.tup [r.1, r.2])
/-- Is what `_deadline_remaining` gives at most 0? -/
def timeUp (endtime : O) : M U O Bool := do
  let d ← W.call "_deadline_remaining(_)" [endtime]
  W.test "_ <= _" [d, (W.int 0)]
/-- A TimeoutExpired with `args` and the timeout -/
def expired (self : O) (timeout : O) : M U O Bool := do
  let c ← W.attr "args" self
  raise (W.exc "TimeoutExpired" [c, timeout])
/-- The smaller of what remains and `_MAXIMUM_WAIT_TIMEOUT`, but not under 0 -/
def slice (endtime : O) : M U O O := do
  let d ← W.call "_deadline_remaining(_)" [endtime]
  let d ← W.call "min(_, _)" [d, (W.glob "_MAXIMUM_WAIT_TIMEOUT")]
  W.call "max(_, _)" [d, (W.int 0)]
/-- A `select.poll()` is asked for the descriptor until it has an event, in slices of at most `_MAXIMUM_WAIT_TIMEOUT`, each times 1000; if there is none and nothing remains, a TimeoutExpired. -/
def pollPid (n : Nat) (self : O) (timeout : O) (fd : O) : M U O Bool := do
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
        let x ← expired W self timeout
        return .inr x
      else do
        return .inl ()) n ()
  return r
/-- Lib/subprocess.py:2217-2251 -/
def waitPidfd (n : Nat) : O × O → M U O O := fun (self, timeout) => do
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
        do_ W "os.close(_)" [(f.getD W.none)]
        return ())
/-- `control` with the list, 1 and the time, but not under 0; none after an OSError -/
def askQueue (kq : O) (l : O) (d : O) : M U O (Option O) := do
  tryX (do
    let m ← W.call "max(_, _)" [d, (W.int 0)]
    let v ← W.call "_.control(_, _, _)" [kq, l, (W.int 1), m]
    return some v) (on W "OSError" fun e => do
    return none)
/-- An event for the end of the process is given to the queue with the first `control`, and none later. `control` is called until it gives an event, in slices; False after an OSError of it; if there is none and nothing remains, a TimeoutExpired. -/
def queuePid (n : Nat) (self : O) (timeout : O) (kq : O) : M U O Bool := do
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
          return .inl W.none) n (W.lst [v])
  return r
/-- Lib/subprocess.py:2253-2291 -/
def waitKqueue (n : Nat) : O × O → M U O O := fun (self, timeout) => do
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
        do_ W "_.close()" [(f.getD W.none)]
        return ())
/-- `_try_wait`, whose value is unpacked into two. Where the source has the `assert`, a pid that is neither that of the process nor 0 is an AssertionError. If it is that of the process, `_handle_exitstatus` gets the status. Was it? -/
def reap (self : O) (flags : O) (check : Bool) : M U O Bool := do
  let r ← W.call "_._try_wait(_)" [self, flags]
  let r ← W.pair r
  if check = true then do
    let p ← W.attr "pid" self
    let b ← W.test "_ == _" [r.1, p]
    let ok ← (do
      if b = true then do
        return true
      else do
        W.test "_ == _" [r.1, (W.int 0)])
    if ok = false then do
      raise (W.exc "AssertionError" [])
    else do
      let p ← W.attr "pid" self
      let b ← W.test "_ == _" [r.1, p]
      if b = false then do
        return false
      else do
        do_ W "_._handle_exitstatus(_)" [self, r.2]
        return true
  else do
    let p ← W.attr "pid" self
    let b ← W.test "_ == _" [r.1, p]
    if b = false then do
      return false
    else do
      do_ W "_._handle_exitstatus(_)" [self, r.2]
      return true
/-- Does `_wait_pidfd`, or else `_wait_kqueue`, say that the process is gone? -/
def gone (self : O) (timeout : O) : M U O Bool := do
  let v ← W.call "_._wait_pidfd(_)" [self, timeout]
  let b ← W.truth v
  if b = true then do
    return true
  else do
    let v ← W.call "_._wait_kqueue(_)" [self, timeout]
    W.truth v
/-- Under the lock: `returncode` if another thread has set it, or if the child is reaped now. With them True. Else the end time minus the time that has passed since the start, and False -/
def afterGone (self : O) (started : O) (endtime : O) : M U O (O × Bool) := do
  let l ← W.attr "_waitpid_lock" self
  let r ← withE W l fun _x => do
    let r ← W.attr "returncode" self
    if W.isNone r = false then do
      let r ← W.attr "returncode" self
      return (r, true)
    else do
      let b ← reap W self (W.glob "os.WNOHANG") true
      if b = true then do
        let r ← W.attr "returncode" self
        return (r, true)
      else do
        let t ← W.call "_time()" []
        let d ← W.call "_ - _" [t, started]
        let d ← W.call "_ -= _" [endtime, d]
        return (d, false)
  return r
/-- If the lock can be had at once: is `returncode` set by another thread, or the child reaped now? The lock is given back in each case. -/
def lockedTry (self : O) : M U O Bool := do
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
      do_ W "_.release()" [l]
      return ())
/-- Until the child is reaped: when what remains is at most 0, a TimeoutExpired with `args` and the timeout; else a sleep of twice the time of the last one, from 0.0005 on, but not more than what remains and not more than 0.05 -/
def busy (n : Nat) (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let u ← whileX W (fun d => do
    let b ← lockedTry W self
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
/-- As long as `returncode` is None: under the lock, if it is still None, `_try_wait(0)`, and if that gives the pid of the process, `_handle_exitstatus` -/
def forever (n : Nat) (self : O) : M U O Unit := do
  let u ← whileX W (fun u => do
    let r ← W.attr "returncode" self
    if W.isNone r = false then do
      return .inr ()
    else do
      let l ← W.attr "_waitpid_lock" self
      let b ← withE W l fun _x => do
        let r ← W.attr "returncode" self
        if W.isNone r = false then do
          return true
        else do
          let b ← reap W self (W.int 0) false
          return false
      if b = true then do
        return .inr ()
      else do
        return .inl ()) n ()
  return ()
/-- Lib/subprocess.py:2293-2364 -/
def waitInner (n : Nat) : O × O → M U O O := fun (self, timeout) => do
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
          busy W n self timeout x.1
          W.attr "returncode" self
/-- `stdin` is closed; a BrokenPipeError is ignored. -/
def closeQuiet2 (self : O) : M U O Unit := do
  tryX (do
    let f ← W.attr "stdin" self
    do_ W "_.close()" [f]
    return ()) (on W "BrokenPipeError" fun e => do
    return ())
/-- If `stdin` is true and the communication has not started, `_flush_stdin` of it, and if the input is false it is closed, where a BrokenPipeError is ignored. -/
def begin (self : O) (input : O) : M U O Unit := do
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
      let b ← W.truth input
      if b = true then do
        return ()
      else do
        closeQuiet2 W self
        return ()
/-- If the attribute is true, a new list is stored for it in `_fileobj2output`. -/
def newBuffer (self : O) (name : String) : M U O Unit := do
  let f ← W.attr name self
  let b ← W.truth f
  if b = false then do
    return ()
  else do
    let l ← W.call "[]" []
    let d ← W.attr "_fileobj2output" self
    let f ← W.attr name self
    do_ W "_[_] = _" [d, f, l]
    return ()
/-- If the communication has not started, `_fileobj2output` becomes a new dict with a new list for `stdout` and for `stderr`, each if it is true. -/
def buffers (self : O) : M U O Unit := do
  let c ← W.attr "_communication_started" self
  let b ← W.truth c
  if b = true then do
    return ()
  else do
    let d ← W.call "{}" []
    W.setattr "_fileobj2output" self d
    newBuffer W self ("stdout")
    newBuffer W self ("stderr")
    return ()
/-- Its list, or None if the attribute is false -/
def bufferOf (self : O) (name : String) : M U O O := do
  let f ← W.attr name self
  let b ← W.truth f
  if b = false then do
    return W.none
  else do
    let d ← W.attr "_fileobj2output" self
    let f ← W.attr name self
    W.call "_[_]" [d, f]
/-- Is the attribute true and not closed? -/
def open_ (self : O) (name : String) : M U O Bool := do
  let f ← W.attr name self
  let b ← W.truth f
  if b = false then do
    return false
  else do
    let f ← W.attr name self
    let c ← W.attr "closed" f
    let b ← W.truth c
    return !b
/-- An output that is true and not closed is registered for reading. -/
def register (self : O) (q : O) (name : String) : M U O Unit := do
  let b ← open_ W self name
  if b = false then do
    return ()
  else do
    let f ← W.attr name self
    do_ W "_.register(_, _)" [q, f, (W.glob "selectors.EVENT_READ")]
    return ()
/-- `stdin` if it is true, `_input` is, and it is not closed; else None -/
def writable (self : O) : M U O O := do
  let f ← W.attr "stdin" self
  let b ← W.truth f
  if b = false then do
    return W.none
  else do
    let i ← W.attr "_input" self
    let b ← W.truth i
    if b = false then do
      return W.none
    else do
      let f ← W.attr "stdin" self
      let c ← W.attr "closed" f
      let b ← W.truth c
      if b = true then do
        return W.none
      else do
        W.attr "stdin" self
/-- `stdin` is registered for writing if it is true, not closed, and there is input; the two outputs for reading. `_communicate_io_posix` gets all this, with `close_on_eof=True`; it gives the new offset, which is kept if there is input, and whether all is done. -/
def exchange (self : O) (q : O) (view : O) (off : O) (endtime : O) : M U O O := do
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
    W.setattr "_input_offset" self r.1
    return r.2
/-- The pieces joined, None for None -/
def joinAll (l : O) : M U O O := do
  if W.isNone l = true then do
    return W.none
  else do
    W.call "_.join(_)" [(W.glob "b''"), l]
/-- None for None, else `_translate_newlines` with the `encoding` and the `errors` of the file -/
def toText (self : O) (x : O) (name : String) : M U O O := do
  if W.isNone x = true then do
    return W.none
  else do
    let f ← W.attr name self
    let e ← W.attr "encoding" f
    let f ← W.attr name self
    let r ← W.attr "errors" f
    W.call "_._translate_newlines(_, _, _)" [self, x, e, r]
/-- `wait` for what remains; a TimeoutExpired of it gets the timeout that was asked for. The pieces that were read are not put into it. -/
def waitRest (self : O) (endtime : O) (timeout : O) : M U O Unit := do
  tryX (do
    let d ← W.call "_deadline_remaining(_)" [endtime]
    do_ W "_.wait(timeout=_)" [self, d]
    return ()) (on W "TimeoutExpired" fun e => do
    W.setattr "timeout" e timeout
    raise e)
/-- Lib/subprocess.py:2367-2454 -/
def popenTalk : O × O × O × O → M U O O := fun (self, input, endtime, timeout) => do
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
/-- Lib/subprocess.py:2457-2466 -/
def saveInput : O × O → M U O Unit := fun (self, input) => do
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
          W.setattr "_input" self i
          return ()
/-- Lib/subprocess.py:2469-2499 -/
def sendSignal : O × O → M U O Unit := fun (self, sig) => do
  do_ W "_.poll()" [self]
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    return ()
  else do
    tryX (do
      let p ← W.attr "pid" self
      do_ W "os.kill(_, _)" [p, sig]
      return ()) (on W "ProcessLookupError" fun e => do
      return ())
/-- Lib/subprocess.py:2501-2504 -/
def terminate : O → M U O Unit := fun self => do
  do_ W "_.send_signal(_)" [self, (W.glob "signal.SIGTERM")]
  return ()
/-- Lib/subprocess.py:2506-2509 -/
def killIt : O → M U O Unit := fun self => do
  do_ W "_.send_signal(_)" [self, (W.glob "signal.SIGKILL")]
  return ()
end
end PyLean.CoreLibs.SubprocMod
