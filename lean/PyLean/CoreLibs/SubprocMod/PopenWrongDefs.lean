import PyLean.CoreLibs.SubprocMod.Popen

/-! Functions that one could write in place of those of Popen.lean, each with one mistake of meaning. They are refuted in PopenWrong.lean. -/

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

/-- cuts the text at 80 characters -/
def popenRepr_w1 : O → M U O T := fun self => do
  let c ← W.attr "__class__" self
  let c ← W.attr "__name__" c
  let t ← W.text c
  let r ← W.attr "returncode" self
  let u ← W.text r
  let g ← W.attr "args" self
  let v ← W.repr g
  let w := cs "<" ++ t ++ cs ": returncode: " ++ u ++ cs " args: " ++ v ++ cs ">"
  if w.length > 80 then do
    return w.take 80 ++ cs "...>"
  else do
    return w
/-- forgets the end of a long text -/
def popenRepr_w2 : O → M U O T := fun self => do
  let c ← W.attr "__class__" self
  let c ← W.attr "__name__" c
  let t ← W.text c
  let r ← W.attr "returncode" self
  let u ← W.text r
  let g ← W.attr "args" self
  let v ← W.repr g
  let w := cs "<" ++ t ++ cs ": returncode: " ++ u ++ cs " args: " ++ v ++ cs ">"
  if w.length > 80 then do
    return w.take 76
  else do
    return w
/-- writes the text of the arguments -/
def popenRepr_w3 : O → M U O T := fun self => do
  let c ← W.attr "__class__" self
  let c ← W.attr "__name__" c
  let t ← W.text c
  let r ← W.attr "returncode" self
  let u ← W.text r
  let g ← W.attr "args" self
  let v ← W.text g
  let w := cs "<" ++ t ++ cs ": returncode: " ++ u ++ cs " args: " ++ v ++ cs ">"
  if w.length > 80 then do
    return w.take 76 ++ cs "...>"
  else do
    return w
/-- gives an attribute of its own name, which nobody sets -/
def universalNewlines_w1 : O → M U O O := fun self => do
  W.attr "universal_newlines" self
/-- gives `encoding` -/
def universalNewlines_w2 : O → M U O O := fun self => do
  W.attr "encoding" self
/-- stores the value itself -/
def universalNewlinesSet_w1 : O × O → M U O Unit := fun (self, value) => do
  let b ← W.truth value
  W.setattr "text_mode" self value
  return ()
/-- stores the opposite -/
def universalNewlinesSet_w2 : O × O → M U O Unit := fun (self, value) => do
  let b ← W.truth value
  W.setattr "text_mode" self (W.bool !b)
  return ()
/-- calls itself -/
def popenTranslate_w1 : O × O × O × O → M U O O := fun (self, data, encoding, errors) => do
  W.call "_._translate_newlines(_, _, _)" [self, data, encoding, errors]
/-- exchanges the encoding and the errors -/
def popenTranslate_w2 : O × O × O × O → M U O O := fun (self, data, encoding, errors) => do
  W.call "_translate_newlines(_, _, _)" [data, errors, encoding]
/-- gives None -/
def popenEnter_w1 : O → M U O O := fun self => do
  return W.none
/-- its part `exitWait` -/
def popenExit_w1_exitWait (self : O) (t : O) : M U O Unit := do
  let b := false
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
/-- waits without an end after a KeyboardInterrupt too -/
def popenExit_w1 : O × O × O × O → M U O Unit := fun (self, exc_type, value, traceback) => do
  closeIf W self ("stdout")
  closeIf W self ("stderr")
  finallyX (do
    closeIf W self ("stdin")
    return ()) (do
    popenExit_w1_exitWait W self exc_type
    return ())
/-- waits before it closes `stdin`, so that a child that reads it never ends -/
def popenExit_w2 : O × O × O × O → M U O Unit := fun (self, exc_type, value, traceback) => do
  closeIf W self ("stdout")
  closeIf W self ("stderr")
  finallyX (do
    exitWait W self exc_type
    return ()) (do
    closeIf W self ("stdin")
    return ())
/-- leaves `stderr` open -/
def popenExit_w3 : O × O × O × O → M U O Unit := fun (self, exc_type, value, traceback) => do
  closeIf W self ("stdout")
  finallyX (do
    closeIf W self ("stdin")
    return ()) (do
    exitWait W self exc_type
    return ())
/-- its part `exitWait` -/
def popenExit_w4_exitWait (self : O) (t : O) : M U O Unit := do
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
    return ()
/-- does not set the time to 0 -/
def popenExit_w4 : O × O × O × O → M U O Unit := fun (self, exc_type, value, traceback) => do
  closeIf W self ("stdout")
  closeIf W self ("stderr")
  finallyX (do
    closeIf W self ("stdin")
    return ()) (do
    popenExit_w4_exitWait W self exc_type
    return ())
/-- does not ask again whether the child has ended, so that one that has is kept -/
def popenDel_w1 : O × Option O × Option O → M U O Unit := fun (self, maxsize', warn') => do
  let maxsize := maxsize'.getD (W.glob "sys.maxsize")
  let warn := warn'.getD (W.glob "warnings.warn")
  let c ← W.attr "_child_created" self
  let b ← W.truth c
  if b = false then do
    return ()
  else do
    warnRunning W self warn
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
/-- forgets a child that still runs -/
def popenDel_w2 : O × Option O × Option O → M U O Unit := fun (self, maxsize', warn') => do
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
        return ()
/-- its part `warnRunning` -/
def popenDel_w3_warnRunning (self : O) (warn : O) : M U O Unit := do
  let r ← W.attr "returncode" self
  if false = true then do
    return ()
  else do
    let p ← W.attr "pid" self
    let t ← W.call "_ % _" [(W.s "subprocess %s is still running"), p]
    do_ W "_(_, _, source=_)" [warn, t, (W.glob "ResourceWarning"), self]
    return ()
/-- warns also about a child that has ended -/
def popenDel_w3 : O × Option O × Option O → M U O Unit := fun (self, maxsize', warn') => do
  let maxsize := maxsize'.getD (W.glob "sys.maxsize")
  let warn := warn'.getD (W.glob "warnings.warn")
  let c ← W.attr "_child_created" self
  let b ← W.truth c
  if b = false then do
    return ()
  else do
    popenDel_w3_warnRunning W self warn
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
/-- opens it each time, so that the first one is never closed -/
def getDevnull_w1 : O → M U O O := fun self => do
  let b := false
  let u ← (do
    if b = true then do
      return ()
    else do
      let d ← W.call "os.open(_, _)" [(W.glob "os.devnull"), (W.glob "os.O_RDWR")]
      W.setattr "_devnull" self d
      return ())
  W.attr "_devnull" self
/-- opens it only for reading, so that the child cannot write to it -/
def getDevnull_w2 : O → M U O O := fun self => do
  let b ← W.test "hasattr(_, '_devnull')" [self]
  let u ← (do
    if b = true then do
      return ()
    else do
      let d ← W.call "os.open(_, _)" [(W.glob "os.devnull"), (W.glob "os.O_RDONLY")]
      W.setattr "_devnull" self d
      return ())
  W.attr "_devnull" self
/-- lets the BrokenPipeError of a child that does not read go on -/
def stdinWrite_w1 : O × O → M U O Unit := fun (self, input) => do
  let b ← W.truth input
  let u ← (do
    if b = false then do
      return ()
    else do
      tryX (do
        let f ← W.attr "stdin" self
        do_ W "_.write(_)" [f, input]
        return ()) (on2 W "TimeoutError" (fun e => do
        return ()) "OSError" fun e => do
        pipeError W e))
  tryX (do
    let f ← W.attr "stdin" self
    do_ W "_.close()" [f]
    return ()) (on2 W "TimeoutError" (fun e => do
    return ()) "OSError" fun e => do
    pipeError W e)
/-- leaves the pipe open, so that the child waits for more -/
def stdinWrite_w2 : O × O → M U O Unit := fun (self, input) => do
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
    return ()) (on2 W "BrokenPipeError" (fun e => do
    return ()) "OSError" fun e => do
    pipeError W e)
/-- its part `pipeError` -/
def stdinWrite_w3_pipeError (e : O) : M U O Unit := do
  let x ← W.attr "errno" e
  let b ← W.test "_ == _" [x, (W.glob "errno.EINVAL")]
  if b = true then do
    return ()
  else do
    return ()
/-- ignores every OSError -/
def stdinWrite_w3 : O × O → M U O Unit := fun (self, input) => do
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
        stdinWrite_w3_pipeError W e))
  tryX (do
    let f ← W.attr "stdin" self
    do_ W "_.close()" [f]
    return ()) (on2 W "BrokenPipeError" (fun e => do
    return ()) "OSError" fun e => do
    stdinWrite_w3_pipeError W e)
/-- waits for the child without the timeout after the pipes are closed -/
def popenCommunicate_w1 : O × Option O × Option O → M U O O := fun (self, input', timeout') => do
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
        do_ W "_.wait()" [self]
        return (W.tup [r.1, r.2])) (on W "TimeoutExpired" fun e => do
        W.setattr "timeout" e timeout
        raise e)
/-- notes only a communication without an exception as started -/
def popenCommunicate_w2 : O × Option O × Option O → M U O O := fun (self, input', timeout') => do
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
        return ()))
      tryX (do
        let d ← W.call "_deadline_remaining(_)" [t]
        do_ W "_.wait(timeout=_)" [self, d]
        return (W.tup [r.1, r.2])) (on W "TimeoutExpired" fun e => do
        W.setattr "timeout" e timeout
        raise e)
/-- its part `simple` -/
def popenCommunicate_w3_simple (self : O) (timeout : O) : M U O Bool := do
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
      return (decide (1 ≤ c))
/-- reads one pipe to its end although there are two -/
def popenCommunicate_w3 : O × Option O × Option O → M U O O := fun (self, input', timeout') => do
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
    let b ← popenCommunicate_w3_simple W self timeout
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
/-- reports what remained as the timeout -/
def popenCommunicate_w4 : O × Option O × Option O → M U O O := fun (self, input', timeout') => do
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
        raise e)
/-- goes on with new input after a timeout -/
def popenCommunicate_w5 : O × Option O × Option O → M U O O := fun (self, input', timeout') => do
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
    return W.none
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
/-- gives `returncode` without asking -/
def popenPoll_w1 : O → M U O O := fun self => do
  W.call "_.returncode" [self]
/-- gives the status `None` as 0 -/
def popenPoll_w2 : O → M U O O := fun self => do
  let r ← W.call "_._internal_poll()" [self]
  if W.isNone r = true then do
    return (W.int 0)
  else do
    return r
/-- loses the output that was read before the timeout -/
def checkTimeout_w1 : O × O × O × O × O × Option O → M U O Unit := fun (self, endtime, orig_timeout, stdout_seq, stderr_seq, skip') => do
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
      raise (W.exc "TimeoutExpired" [c, orig_timeout, (dctS W [("output", W.none), ("stderr", e)])])
/-- names the end time in place of the timeout -/
def checkTimeout_w2 : O × O × O × O × O × Option O → M U O Unit := fun (self, endtime, orig_timeout, stdout_seq, stderr_seq, skip') => do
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
      raise (W.exc "TimeoutExpired" [c, endtime, (dctS W [("output", o), ("stderr", e)])])
/-- looks at the clock although it is told not to -/
def checkTimeout_w3 : O × O × O × O × O × Option O → M U O Unit := fun (self, endtime, orig_timeout, stdout_seq, stderr_seq, skip') => do
  let skip := skip'.getD (W.bool false)
  if W.isNone endtime = true then do
    return ()
  else do
    let b ← W.truth skip
    let b ← (do
      if false = true then do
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
/-- gives the status after a KeyboardInterrupt as if nothing had been -/
def popenWait_w1 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← endOf W timeout
  tryX (do
    W.call "_._wait(timeout=_)" [self, timeout]) (on W "KeyboardInterrupt" fun e => do
    interrupted W self timeout t
    W.attr "returncode" self)
/-- does not wait again -/
def popenWait_w2 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← endOf W timeout
  tryX (do
    W.call "_._wait(timeout=_)" [self, timeout]) (on W "KeyboardInterrupt" fun e => do
    raise e)
/-- its part `interrupted` -/
def popenWait_w3_interrupted (self : O) (timeout : O) (endtime : O) : M U O Unit := do
  let x ← W.attr "_sigint_wait_secs" self
  let t ← (do
    if W.isNone timeout = true then do
      return x
    else do
      let r ← W.call "_deadline_remaining(_)" [endtime]
      W.call "min(_, _)" [x, r])
  tryX (do
    do_ W "_._wait(timeout=_)" [self, t]
    return ()) (on W "TimeoutExpired" fun e => do
    return ())
/-- waits as often as there is a KeyboardInterrupt, as `_sigint_wait_secs` stays -/
def popenWait_w3 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← endOf W timeout
  tryX (do
    W.call "_._wait(timeout=_)" [self, timeout]) (on W "KeyboardInterrupt" fun e => do
    popenWait_w3_interrupted W self timeout t
    raise e)
/-- its part `closeOne` -/
def closePipeFds_w1_closeOne (stack : O) (child : O) (own : O) (devnull : O) : M U O Unit := do
  let b ← W.test "_ != _" [child, (W.int (-1))]
  if b = false then do
    return ()
  else do
    let b ← W.test "_ != _" [own, (W.int (-1))]
    if b = false then do
      return ()
    else do
      let b := true
      if b = false then do
        return ()
      else do
        do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), child]
        return ()
/-- closes `_devnull` twice, if it is the child's end of a pipe -/
def closePipeFds_w1 : O × O × O × O × O × O × O → M U O Unit := fun (self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "getattr(_, '_devnull', _)" [self, W.none]
  let c ← W.call "contextlib.ExitStack()" []
  let u ← withE W c fun stack => do
    closePipeFds_w1_closeOne W stack p2cread p2cwrite d
    closePipeFds_w1_closeOne W stack c2pwrite c2pread d
    closePipeFds_w1_closeOne W stack errwrite errread d
    if W.isNone d = true then do
      return ()
    else do
      do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), d]
      return ()
  W.setattr "_closed_child_pipe_fds" self (W.bool true)
  return ()
/-- its part `closeOne` -/
def closePipeFds_w2_closeOne (stack : O) (child : O) (own : O) (devnull : O) : M U O Unit := do
  let b ← W.test "_ != _" [child, (W.int (-1))]
  if b = false then do
    return ()
  else do
    let b := true
    if b = false then do
      return ()
    else do
      let b ← W.test "_ != _" [child, devnull]
      if b = false then do
        return ()
      else do
        do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), child]
        return ()
/-- closes a descriptor that was given to it -/
def closePipeFds_w2 : O × O × O × O × O × O × O → M U O Unit := fun (self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "getattr(_, '_devnull', _)" [self, W.none]
  let c ← W.call "contextlib.ExitStack()" []
  let u ← withE W c fun stack => do
    closePipeFds_w2_closeOne W stack p2cread p2cwrite d
    closePipeFds_w2_closeOne W stack c2pwrite c2pread d
    closePipeFds_w2_closeOne W stack errwrite errread d
    if W.isNone d = true then do
      return ()
    else do
      do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), d]
      return ()
  W.setattr "_closed_child_pipe_fds" self (W.bool true)
  return ()
/-- does not note that they are closed -/
def closePipeFds_w3 : O × O × O × O × O × O × O → M U O Unit := fun (self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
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
  return ()
/-- closes the own ends of the outputs -/
def closePipeFds_w4 : O × O × O × O × O × O × O → M U O Unit := fun (self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) => do
  let d ← W.call "getattr(_, '_devnull', _)" [self, W.none]
  let c ← W.call "contextlib.ExitStack()" []
  let u ← withE W c fun stack => do
    closeOne W stack p2cread p2cwrite d
    closeOne W stack c2pread c2pwrite d
    closeOne W stack errwrite errread d
    if W.isNone d = true then do
      return ()
    else do
      do_ W "_.callback(_, _)" [stack, (W.glob "os.close"), d]
      return ()
  W.setattr "_closed_child_pipe_fds" self (W.bool true)
  return ()
/-- its part `closeEach` -/
def onErrorCloser_w1_closeEach (n : Nat) (l : O) : M U O Unit := do
  let u ← over W n l () fun u f => do
    tryX (do
      do_ W "os.close(_)" [f]
      return ()) (on W "OSError" fun e => do
      raise e)
  return ()
/-- stops at the first descriptor that cannot be closed -/
def onErrorCloser_w1 (n : Nat) : O → M U O Unit := fun self => do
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
    onErrorCloser_w1_closeEach W n l
    raise e)
/-- keeps the attribute `_devnull`, so that `__init__` closes it again -/
def onErrorCloser_w2 (n : Nat) : O → M U O Unit := fun self => do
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
        return ())
    closeEach W n l
    raise e)
/-- swallows the exception -/
def onErrorCloser_w3 (n : Nat) : O → M U O Unit := fun self => do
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
    return ())
end
end PyLean.CoreLibs.SubprocMod
