import PyLean.CoreLibs.SubprocMod.Base

/-! Lib/subprocess.py:1251-1510, CPython 3.15.2: the methods of `Popen` that are the same on all platforms, without `__init__`, over the world of steps -/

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

/-- Lib/subprocess.py:1251-1258 -/
def popenRepr : O → M U O T := fun self => do
  let c ← W.attr "__class__" self
  let c ← W.attr "__name__" c
  let t ← W.text c
  let r ← W.attr "returncode" self
  let u ← W.text r
  let g ← W.attr "args" self
  let v ← W.repr g
  let w := cs "<" ++ t ++ cs ": returncode: " ++ u ++ cs " args: " ++ v ++ cs ">"
  if w.length > 80 then do
    return w.take 76 ++ cs "...>"
  else do
    return w
/-- Lib/subprocess.py:1263-1266 -/
def universalNewlines : O → M U O O := fun self => do
  W.attr "text_mode" self
/-- Lib/subprocess.py:1269-1270 -/
def universalNewlinesSet : O × O → M U O Unit := fun (self, value) => do
  let b ← W.truth value
  W.setattr "text_mode" self (W.bool b)
  return ()
/-- Lib/subprocess.py:1272-1274 -/
def popenTranslate : O × O × O × O → M U O O := fun (self, data, encoding, errors) => do
  W.call "_translate_newlines(_, _, _)" [data, encoding, errors]
/-- Lib/subprocess.py:1276-1277 -/
def popenEnter : O → M U O O := fun self => do
  let _ := W
  return self
/-- If the attribute is true, it is read again and closed. -/
def closeIf (self : O) (name : String) : M U O Unit := do
  let f ← W.attr name self
  let b ← W.truth f
  if b = false then do
    return ()
  else do
    let f ← W.attr name self
    do_ W "_.close()" [f]
    return ()
/-- Without a KeyboardInterrupt, `wait()`. With one: if `_sigint_wait_secs` is over 0, `_wait` for this time, where a TimeoutExpired is ignored; and then it is set to 0. -/
def exitWait (self : O) (t : O) : M U O Unit := do
  let b ← W.test "_ == _" [t, (W.glob "KeyboardInterrupt")]
  if b = false then do
    do_ W "_.wait()" [self]
    return ()
  else do
    let x ← W.attr "_sigint_wait_secs" self
    let b ← W.test "_ > _" [x, (W.int 0)]
    let u ← (do
      if b = false then do
        return ()
      else do
        tryX (do
          let x ← W.attr "_sigint_wait_secs" self
          do_ W "_._wait(timeout=_)" [self, x]
          return ()) (on W "TimeoutExpired" fun e => do
          return ()))
    W.setattr "_sigint_wait_secs" self (W.int 0)
    return ()
/-- Lib/subprocess.py:1279-1304 -/
def popenExit : O × O × O × O → M U O Unit := fun (self, exc_type, value, traceback) => do
  closeIf W self ("stdout")
  closeIf W self ("stderr")
  finallyX (do
    closeIf W self ("stdin")
    return ()) (do
    exitWait W self exc_type
    return ())
/-- A ResourceWarning `subprocess <pid> is still running` with the process as its source, if `returncode` is None -/
def warnRunning (self : O) (warn : O) : M U O Unit := do
  let r ← W.attr "returncode" self
  if W.isNone r = false then do
    return ()
  else do
    let p ← W.attr "pid" self
    let t ← W.call "_ % _" [(W.s "subprocess %s is still running"), p]
    do_ W "_(_, _, source=_)" [warn, t, (W.glob "ResourceWarning"), self]
    return ()
/-- Lib/subprocess.py:1306-1319 -/
def popenDel : O × Option O × Option O → M U O Unit := fun (self, maxsize', warn') => do
  let maxsize := maxsize'.getD (W.glob "sys.maxsize")
  let warn := warn'.getD (W.glob "warnings.warn")
  let c ← W.attr "_child_created" self
  let b ← W.truth c
  if b = false then do
    return ()
  else do
    warnRunning W self warn
    do_ W "_._internal_poll(_deadstate=_)" [self, maxsize]
    let r ← W.attr "returncode" self
    if W.isNone r = false then do
      return ()
    else do
      let a ← W.call "_active" []
      if W.isNone a = true then do
        return ()
      else do
        do_ W "_active.append(_)" [self]
        return ()
/-- Lib/subprocess.py:1321-1324 -/
def getDevnull : O → M U O O := fun self => do
  let b ← W.test "hasattr(_, '_devnull')" [self]
  let u ← (do
    if b = true then do
      return ()
    else do
      let d ← W.call "os.open(_, _)" [(W.glob "os.devnull"), (W.glob "os.O_RDWR")]
      W.setattr "_devnull" self d
      return ())
  W.attr "_devnull" self
/-- An OSError with the `errno` EINVAL is ignored; else it goes on. -/
def pipeError (e : O) : M U O Unit := do
  let x ← W.attr "errno" e
  let b ← W.test "_ == _" [x, (W.glob "errno.EINVAL")]
  if b = true then do
    return ()
  else do
    raise e
/-- Lib/subprocess.py:1326-1349 -/
def stdinWrite : O × O → M U O Unit := fun (self, input) => do
  let b ← W.truth input
  let u ← (do
    if b = false then do
      return ()
    else do
      tryX (do
        let f ← W.attr "stdin" self
        do_ W "_.write(_)" [f, input]
        return ()) (on2 W "BrokenPipeError" (fun e => do
        return ()) "OSError" fun e => do
        pipeError W e))
  tryX (do
    let f ← W.attr "stdin" self
    do_ W "_.close()" [f]
    return ()) (on2 W "BrokenPipeError" (fun e => do
    return ()) "OSError" fun e => do
    pipeError W e)
/-- `l.count(None)`: an item counts if it is None or, by `==`, equal to it. -/
def countNone (l : List O) : M U O Nat := do
  let c ← eachX (fun c x => do
    if W.isNone x = true then do
      return (c + 1)
    else do
      let b ← W.test "_ == _" [x, W.none]
      if b = true then do
        return (c + 1)
      else do
        return c) l 0
  return c
/-- With `stdin` true, `_stdin_write` of the input. Else with `stdout` true, all is read from it and it is closed; else the same for `stderr`. -/
def onePipe (self : O) (input : O) : M U O (O × O) := do
  let f ← W.attr "stdin" self
  let b ← W.truth f
  if b = true then do
    do_ W "_._stdin_write(_)" [self, input]
    return (W.none, W.none)
  else do
    let f ← W.attr "stdout" self
    let b ← W.truth f
    if b = true then do
      let f ← W.attr "stdout" self
      let r ← W.call "_.read()" [f]
      let f ← W.attr "stdout" self
      do_ W "_.close()" [f]
      return (r, W.none)
    else do
      let f ← W.attr "stderr" self
      let b ← W.truth f
      if b = true then do
        let f ← W.attr "stderr" self
        let r ← W.call "_.read()" [f]
        let f ← W.attr "stderr" self
        do_ W "_.close()" [f]
        return (W.none, r)
      else do
        return (W.none, W.none)
/-- After a KeyboardInterrupt: `_sigint_wait_secs`, or with a timeout the smaller of it and of what remains, is the time of one more `_wait`, before which `_sigint_wait_secs` becomes 0; a TimeoutExpired is ignored. -/
def interrupted (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let x ← W.attr "_sigint_wait_secs" self
  let t ← (do
    if W.isNone timeout = true then do
      return x
    else do
      let r ← W.call "_deadline_remaining(_)" [endtime]
      W.call "min(_, _)" [x, r])
  W.setattr "_sigint_wait_secs" self (W.int 0)
  tryX (do
    do_ W "_._wait(timeout=_)" [self, t]
    return ()) (on W "TimeoutExpired" fun e => do
    return ())
/-- Is there no timeout, has the communication not started, and are two of `stdin`, `stdout` and `stderr` None? -/
def simple (self : O) (timeout : O) : M U O Bool := do
  if W.isNone timeout = false then do
    return false
  else do
    let c ← W.attr "_communication_started" self
    let b ← W.truth c
    if b = true then do
      return false
    else do
      let i ← W.attr "stdin" self
      let o ← W.attr "stdout" self
      let x ← W.attr "stderr" self
      let c ← countNone W [i, o, x]
      return (decide (2 ≤ c))
/-- The time now and the timeout, or None without one -/
def endOf (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    let t ← W.call "_time()" []
    W.call "_ + _" [t, timeout]
/-- Lib/subprocess.py:1351-1419 -/
def popenCommunicate : O × Option O × Option O → M U O O := fun (self, input', timeout') => do
  let input := input'.getD W.none
  let timeout := timeout'.getD W.none
  let c ← W.attr "_communication_started" self
  let b ← W.truth c
  let b ← (do
    if b = false then do
      return false
    else do
      W.truth input)
  if b = true then do
    fail W "ValueError" (cs "Cannot send input after starting communication")
  else do
    let b ← simple W self timeout
    if b = true then do
      let r ← onePipe W self input
      do_ W "_.wait()" [self]
      return (W.tup [r.1, r.2])
    else do
      let t ← endOf W timeout
      let r ← (finallyX (do
        tryX (do
          let r ← W.call "_._communicate(_, _, _)" [self, input, t, timeout]
          W.pair r) (on W "KeyboardInterrupt" fun e => do
          interrupted W self timeout t
          raise e)) (do
        W.setattr "_communication_started" self (W.bool true)
        return ()))
      tryX (do
        let d ← W.call "_deadline_remaining(_)" [t]
        do_ W "_.wait(timeout=_)" [self, d]
        return (W.tup [r.1, r.2])) (on W "TimeoutExpired" fun e => do
        W.setattr "timeout" e timeout
        raise e)
/-- Lib/subprocess.py:1422-1425 -/
def popenPoll : O → M U O O := fun self => do
  W.call "_._internal_poll()" [self]
/-- The pieces joined if the list is true, else None -/
def joined (seq : O) : M U O O := do
  let b ← W.truth seq
  if b = false then do
    return W.none
  else do
    W.call "_.join(_)" [(W.glob "b''"), seq]
/-- Lib/subprocess.py:1428-1437 -/
def checkTimeout : O × O × O × O × O × Option O → M U O Unit := fun (self, endtime, orig_timeout, stdout_seq, stderr_seq, skip') => do
  let skip := skip'.getD (W.bool false)
  if W.isNone endtime = true then do
    return ()
  else do
    let b ← W.truth skip
    let b ← (do
      if b = true then do
        return true
      else do
        let t ← W.call "_time()" []
        W.test "_ > _" [t, endtime])
    if b = false then do
      return ()
    else do
      let c ← W.attr "args" self
      let o ← joined W stdout_seq
      let e ← joined W stderr_seq
      raise (W.exc "TimeoutExpired" [c, orig_timeout, (dctS W [("output", o), ("stderr", e)])])
/-- Lib/subprocess.py:1440-1461 -/
def popenWait : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← endOf W timeout
  tryX (do
    W.call "_._wait(timeout=_)" [self, timeout]) (on W "KeyboardInterrupt" fun e => do
    interrupted W self timeout t
    raise e)
/-- `os.close` of the end of the child is put on the stack if it and the own end are not -1 and it is not `_devnull`. -/
def closeOne (stack : O) (child : O) (own : O) (devnull : O) : M U O Unit := do
  let b ← W.test "_ != _" [child, (W.int (-1))]
  if b = false then do
    return ()
  else do
    let b ← W.test "_ != _" [own, (W.int (-1))]
    if b = false then do
      return ()
    else do
      let b ← W.test "_ != _" [child, devnull]
      if b = false then do
        return ()
      else do
        do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), child]
        return ()
/-- Lib/subprocess.py:1463-1490 -/
def closePipeFds : O × O × O × O × O × O × O → M U O Unit := fun (self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "getattr(_, '_devnull', _)" [self, W.none]
  let c ← W.call "contextlib.ExitStack()" []
  let u ← withE W c fun stack => do
    closeOne W stack p2cread p2cwrite d
    closeOne W stack c2pwrite c2pread d
    closeOne W stack errwrite errread d
    if W.isNone d = true then do
      return ()
    else do
      do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), d]
      return ()
  W.setattr "_closed_child_pipe_fds" self (W.bool true)
  return ()
/-- Each descriptor of the list is closed; an OSError is ignored. -/
def closeEach (n : Nat) (l : O) : M U O Unit := do
  let u ← over W n l () fun u f => do
    tryX (do
      do_ W "os.close(_)" [f]
      return ()) (on W "OSError" fun e => do
      return ())
  return ()
/-- Lib/subprocess.py:1493-1510 -/
def onErrorCloser (n : Nat) : O → M U O Unit := fun self => do
  let l ← W.call "[]" []
  tryX (do
    do_ W "yield _" [l]
    return ()) (onAll fun e => do
    let b ← W.test "hasattr(_, '_devnull')" [self]
    let u ← (do
      if b = false then do
        return ()
      else do
        let d ← W.attr "_devnull" self
        do_ W "_.append(_)" [l, d]
        do_ W "del _._devnull" [self]
        return ())
    closeEach W n l
    raise e)
end
end PyLean.CoreLibs.SubprocMod
