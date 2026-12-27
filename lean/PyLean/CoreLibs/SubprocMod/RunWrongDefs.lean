import PyLean.CoreLibs.SubprocMod.Run

/-! Functions that one could write in place of those of Run.lean, each with one mistake of meaning. They are refuted in RunWrong.lean. -/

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

/-- stores the output as `stdout`, which the setter would take, too -/
def errInit_w1 : O × O × O × Option O × Option O → M U O Unit := fun (self, returncode, cmd, output', stderr') => do
  let output := output'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "returncode" self returncode
  W.setattr "cmd" self cmd
  W.setattr "stdout" self output
  W.setattr "stderr" self stderr
  return ()
/-- exchanges output and stderr -/
def errInit_w2 : O × O × O × Option O × Option O → M U O Unit := fun (self, returncode, cmd, output', stderr') => do
  let output := output'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "returncode" self returncode
  W.setattr "cmd" self cmd
  W.setattr "output" self stderr
  W.setattr "stderr" self output
  return ()
/-- its part `isSignal` -/
def errStr_w1_isSignal (self : O) : M U O Bool := do
  let r ← W.attr "returncode" self
  let b ← W.test "isinstance(_, int)" [r]
  if b = false then do
    return false
  else do
    let r ← W.attr "returncode" self
    W.test "_ <= _" [r, (W.int 0)]
/-- takes an exit status of 0 for a signal too -/
def errStr_w1 : O → M U O O := fun self => do
  let b ← errStr_w1_isSignal W self
  if b = false then do
    let c ← W.attr "cmd" self
    let t ← W.repr c
    let r ← W.attr "returncode" self
    let u ← W.text r
    return W.str (cs "Command " ++ t ++ cs " returned non-zero exit status " ++ u ++ cs ".")
  else do
    tryX (do
      let c ← W.attr "cmd" self
      let t ← W.text c
      let r ← W.attr "returncode" self
      let r ← W.call "-_" [r]
      let g ← W.call "signal.Signals(_)" [r]
      let u ← W.repr g
      return W.str (cs "Command '" ++ t ++ cs "' died with " ++ u ++ cs ".")) (on W "ValueError" fun e => do
      let c ← W.attr "cmd" self
      let r ← W.attr "returncode" self
      let r ← W.call "-_" [r]
      let t ← W.text c
      let u ← W.text r
      return W.str (cs "Command '" ++ t ++ cs "' died with unknown signal " ++ u ++ cs "."))
/-- lets the ValueError of an unknown signal go on -/
def errStr_w2 : O → M U O O := fun self => do
  let b ← isSignal W self
  if b = false then do
    let c ← W.attr "cmd" self
    let t ← W.repr c
    let r ← W.attr "returncode" self
    let u ← W.text r
    return W.str (cs "Command " ++ t ++ cs " returned non-zero exit status " ++ u ++ cs ".")
  else do
    tryX (do
      let c ← W.attr "cmd" self
      let t ← W.text c
      let r ← W.attr "returncode" self
      let r ← W.call "-_" [r]
      let g ← W.call "signal.Signals(_)" [r]
      let u ← W.repr g
      return W.str (cs "Command '" ++ t ++ cs "' died with " ++ u ++ cs ".")) (on W "KeyError" fun e => do
      let c ← W.attr "cmd" self
      let r ← W.attr "returncode" self
      let r ← W.call "-_" [r]
      let t ← W.text c
      let u ← W.text r
      return W.str (cs "Command '" ++ t ++ cs "' died with unknown signal " ++ u ++ cs "."))
/-- writes the number with its sign -/
def errStr_w3 : O → M U O O := fun self => do
  let b ← isSignal W self
  if b = false then do
    let c ← W.attr "cmd" self
    let t ← W.repr c
    let r ← W.attr "returncode" self
    let u ← W.text r
    return W.str (cs "Command " ++ t ++ cs " returned non-zero exit status " ++ u ++ cs ".")
  else do
    tryX (do
      let c ← W.attr "cmd" self
      let t ← W.text c
      let r ← W.attr "returncode" self
      let r ← W.call "-_" [r]
      let g ← W.call "signal.Signals(_)" [r]
      let u ← W.repr g
      return W.str (cs "Command '" ++ t ++ cs "' died with " ++ u ++ cs ".")) (on W "ValueError" fun e => do
      let c ← W.attr "cmd" self
      let r ← W.attr "returncode" self
      let t ← W.text c
      let u ← W.text r
      return W.str (cs "Command '" ++ t ++ cs "' died with unknown signal " ++ u ++ cs "."))
/-- gives `stderr` -/
def errStdout_w1 : O → M U O O := fun self => do
  W.attr "stderr" self
/-- looks for an attribute `_stdout` -/
def errStdout_w2 : O → M U O O := fun self => do
  W.attr "_stdout" self
/-- stores it as `stderr` -/
def errStdoutSet_w1 : O × O → M U O Unit := fun (self, value) => do
  W.setattr "stderr" self value
  return ()
/-- sets the output to None -/
def errStdoutSet_w2 : O × O → M U O Unit := fun (self, value) => do
  W.setattr "output" self W.none
  return ()
/-- exchanges cmd and timeout -/
def timeInit_w1 : O × O × O × Option O × Option O → M U O Unit := fun (self, cmd, timeout, output', stderr') => do
  let output := output'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "cmd" self timeout
  W.setattr "timeout" self cmd
  W.setattr "output" self output
  W.setattr "stderr" self stderr
  return ()
/-- drops the error output -/
def timeInit_w2 : O × O × O × Option O × Option O → M U O Unit := fun (self, cmd, timeout, output', stderr') => do
  let output := output'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "cmd" self cmd
  W.setattr "timeout" self timeout
  W.setattr "output" self output
  W.setattr "stderr" self W.none
  return ()
/-- writes the repr of the command -/
def timeStr_w1 : O → M U O O := fun self => do
  let c ← W.attr "cmd" self
  let t ← W.repr c
  let r ← W.attr "timeout" self
  let u ← W.text r
  return W.str (cs "Command '" ++ t ++ cs "' timed out after " ++ u ++ cs " seconds")
/-- names the output in place of the timeout -/
def timeStr_w2 : O → M U O O := fun self => do
  let c ← W.attr "cmd" self
  let t ← W.text c
  let r ← W.attr "output" self
  let u ← W.text r
  return W.str (cs "Command '" ++ t ++ cs "' timed out after " ++ u ++ cs " seconds")
/-- gives `stderr` -/
def timeStdout_w1 : O → M U O O := fun self => do
  W.attr "stderr" self
/-- looks for an attribute `_stdout` -/
def timeStdout_w2 : O → M U O O := fun self => do
  W.attr "_stdout" self
/-- stores it as `stderr` -/
def timeStdoutSet_w1 : O × O → M U O Unit := fun (self, value) => do
  W.setattr "stderr" self value
  return ()
/-- sets the output to None -/
def timeStdoutSet_w2 : O × O → M U O Unit := fun (self, value) => do
  W.setattr "output" self W.none
  return ()
/-- goes over the list itself, so that a removal skips the next item -/
def cleanupActive_w1 (n : Nat) : Unit → M U O Unit := fun _ => do
  let a ← W.call "_active" []
  if W.isNone a = true then do
    return ()
  else do
    let a ← W.call "_active" []
    let l := a
    let u ← over W n l () fun u inst => do
      let r ← W.call "_._internal_poll(_deadstate=_)" [inst, (W.glob "sys.maxsize")]
      if W.isNone r = true then do
        return ()
      else do
        tryX (do
          do_ W "_active.remove(_)" [inst]
          return ()) (on W "ValueError" fun e => do
          return ())
    return ()
/-- removes those that are still running -/
def cleanupActive_w2 (n : Nat) : Unit → M U O Unit := fun _ => do
  let a ← W.call "_active" []
  if W.isNone a = true then do
    return ()
  else do
    let a ← W.call "_active" []
    let l ← W.call "_[:]" [a]
    let u ← over W n l () fun u inst => do
      let r ← W.call "_._internal_poll(_deadstate=_)" [inst, (W.glob "sys.maxsize")]
      if W.isNone r = false then do
        return ()
      else do
        tryX (do
          do_ W "_active.remove(_)" [inst]
          return ()) (on W "ValueError" fun e => do
          return ())
    return ()
/-- lets the ValueError go on when another thread was faster -/
def cleanupActive_w3 (n : Nat) : Unit → M U O Unit := fun _ => do
  let a ← W.call "_active" []
  if W.isNone a = true then do
    return ()
  else do
    let a ← W.call "_active" []
    let l ← W.call "_[:]" [a]
    let u ← over W n l () fun u inst => do
      let r ← W.call "_._internal_poll(_deadstate=_)" [inst, (W.glob "sys.maxsize")]
      if W.isNone r = true then do
        return ()
      else do
        tryX (do
          do_ W "_active.remove(_)" [inst]
          return ()) (on W "KeyError" fun e => do
          return ())
    return ()
/-- gives the time since the end -/
def deadlineRemaining_w1 : O → M U O O := fun endtime => do
  if W.isNone endtime = true then do
    return W.none
  else do
    let t ← W.call "_time()" []
    W.call "_ - _" [t, endtime]
/-- takes no deadline for the time 0 -/
def deadlineRemaining_w2 : O → M U O O := fun endtime => do
  if W.isNone endtime = true then do
    return (W.int 0)
  else do
    let t ← W.call "_time()" []
    W.call "_ - _" [endtime, t]
/-- ignores every ValueError -/
def flushStdin_w1 : O → M U O Unit := fun stdin => do
  tryX (do
    do_ W "_.flush()" [stdin]
    return ()) (on2 W "BrokenPipeError" (fun e => do
    return ()) "ValueError" fun e => do
    let c ← W.attr "closed" stdin
    let b ← W.truth c
    if b = false then do
      return ()
    else do
      return ())
/-- lets the BrokenPipeError go on -/
def flushStdin_w2 : O → M U O Unit := fun stdin => do
  tryX (do
    do_ W "_.flush()" [stdin]
    return ()) (on2 W "TimeoutError" (fun e => do
    return ()) "ValueError" fun e => do
    let c ← W.attr "closed" stdin
    let b ← W.truth c
    if b = false then do
      raise e
    else do
      return ())
/-- keeps a memoryview as it is, so that its length counts elements -/
def makeInputView_w1 : O → M U O O := fun data => do
  let b ← W.truth data
  if b = false then do
    return W.none
  else do
    let b ← W.test "isinstance(_, memoryview)" [data]
    if b = true then do
      return data
    else do
      W.call "memoryview(_)" [data]
/-- makes an empty view of empty data -/
def makeInputView_w2 : O → M U O O := fun data => do
  let b ← W.truth data
  if b = false then do
    W.call "memoryview(_)" [data]
  else do
    let b ← W.test "isinstance(_, memoryview)" [data]
    if b = true then do
      W.call "_.cast(_)" [data, (W.s "b")]
    else do
      W.call "memoryview(_)" [data]
/-- replaces `\r` first, so that `\r\n` becomes two lines -/
def translate_w1 : O × O × O → M U O O := fun (data, encoding, errors) => do
  let d ← W.call "_.decode(_, _)" [data, encoding, errors]
  let d ← W.call "_.replace(_, _)" [d, (W.s "\r"), (W.s "\n")]
  W.call "_.replace(_, _)" [d, (W.s "\r\n"), (W.s "\n")]
/-- leaves a single `\r` -/
def translate_w2 : O × O × O → M U O O := fun (data, encoding, errors) => do
  let d ← W.call "_.decode(_, _)" [data, encoding, errors]
  let d ← W.call "_.replace(_, _)" [d, (W.s "\r\n"), (W.s "\n")]
  return d
/-- keeps the line feed -/
def getStatusOutput_w1 : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← (tryX (do
    let d ← shellCheck W cmd encoding errors
    return (d, (W.int 0))) (on W "CalledProcessError" fun e => do
    let d ← W.attr "output" e
    let x ← W.attr "returncode" e
    return (d, x)))
  let l ← W.call "_[_:]" [r.1, (W.int (-1))]
  let b ← W.test "_ == _" [l, (W.s "\n")]
  if true = true then do
    return (W.tup [r.2, r.1])
  else do
    let d ← W.call "_[:_]" [r.1, (W.int (-1))]
    return (W.tup [r.2, d])
/-- gives the status 1 for each failure -/
def getStatusOutput_w2 : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← (tryX (do
    let d ← shellCheck W cmd encoding errors
    return (d, (W.int 0))) (on W "CalledProcessError" fun e => do
    let d ← W.attr "output" e
    let x ← W.attr "returncode" e
    return (d, (W.int 1))))
  let l ← W.call "_[_:]" [r.1, (W.int (-1))]
  let b ← W.test "_ == _" [l, (W.s "\n")]
  if b = false then do
    return (W.tup [r.2, r.1])
  else do
    let d ← W.call "_[:_]" [r.1, (W.int (-1))]
    return (W.tup [r.2, d])
/-- does not catch the failure -/
def getStatusOutput_w3 : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← (tryX (do
    let d ← shellCheck W cmd encoding errors
    return (d, (W.int 0))) (on W "TimeoutExpired" fun e => do
    let d ← W.attr "output" e
    let x ← W.attr "returncode" e
    return (d, x)))
  let l ← W.call "_[_:]" [r.1, (W.int (-1))]
  let b ← W.test "_ == _" [l, (W.s "\n")]
  if b = false then do
    return (W.tup [r.2, r.1])
  else do
    let d ← W.call "_[:_]" [r.1, (W.int (-1))]
    return (W.tup [r.2, d])
/-- its part `shellCheck` -/
def getStatusOutput_w4_shellCheck (cmd : O) (encoding : O) (errors : O) : M U O O := do
  W.call "check_output(_, shell=_, text=_, stderr=_, encoding=_, errors=_)" [cmd, (W.bool true), (W.bool true), (W.int (-1)), encoding, errors]
/-- has the error output apart -/
def getStatusOutput_w4 : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← (tryX (do
    let d ← getStatusOutput_w4_shellCheck W cmd encoding errors
    return (d, (W.int 0))) (on W "CalledProcessError" fun e => do
    let d ← W.attr "output" e
    let x ← W.attr "returncode" e
    return (d, x)))
  let l ← W.call "_[_:]" [r.1, (W.int (-1))]
  let b ← W.test "_ == _" [l, (W.s "\n")]
  if b = false then do
    return (W.tup [r.2, r.1])
  else do
    let d ← W.call "_[:_]" [r.1, (W.int (-1))]
    return (W.tup [r.2, d])
/-- gives the status -/
def getOutput_w1 : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← W.call "getstatusoutput(_, encoding=_, errors=_)" [cmd, encoding, errors]
  W.call "_[_]" [r, (W.int 0)]
/-- loses the encoding -/
def getOutput_w2 : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← W.call "getstatusoutput(_, encoding=_, errors=_)" [cmd, W.none, errors]
  W.call "_[_]" [r, (W.int 1)]
/-- does not kill the child after a timeout -/
def callIt_w1 : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun p => do
    tryX (do
      W.call "_.wait(timeout=_)" [p, timeout]) (onAll fun e => do
      raise e)
  return r
/-- waits without the timeout -/
def callIt_w2 : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun p => do
    tryX (do
      W.call "_.wait()" [p]) (onAll fun e => do
      do_ W "_.kill()" [p]
      raise e)
  return r
/-- kills only after a timeout, and not after a KeyboardInterrupt -/
def callIt_w3 : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun p => do
    tryX (do
      W.call "_.wait(timeout=_)" [p, timeout]) (on W "TimeoutExpired" fun e => do
      do_ W "_.kill()" [p]
      raise e)
  return r
/-- gives the status in place of an exception -/
def checkCall_w1 : (List O) × (List (String × O)) → M U O O := fun (popenargs, kw) => do
  let r ← W.call "call(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let b ← W.truth r
  if b = false then do
    return (W.int 0)
  else do
    if W.isNone (kwGet W kw "args") = false then do
      raise (W.exc "CalledProcessError" [r, (kwGet W kw "args")])
    else do
      if popenargs = [] then do
        fail W "IndexError" (cs "tuple index out of range")
      else do
        return r
/-- names all arguments as the command -/
def checkCall_w2 : (List O) × (List (String × O)) → M U O O := fun (popenargs, kw) => do
  let r ← W.call "call(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let b ← W.truth r
  if b = false then do
    return (W.int 0)
  else do
    if W.isNone (kwGet W kw "args") = false then do
      raise (W.exc "CalledProcessError" [r, (kwGet W kw "args")])
    else do
      if popenargs = [] then do
        fail W "IndexError" (cs "tuple index out of range")
      else do
        raise (W.exc "CalledProcessError" [r, (W.tup popenargs)])
/-- does not look at the keyword `args` -/
def checkCall_w3 : (List O) × (List (String × O)) → M U O O := fun (popenargs, kw) => do
  let r ← W.call "call(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let b ← W.truth r
  if b = false then do
    return (W.int 0)
  else do
    if ((1 : Nat) = 2) then do
      raise (W.exc "CalledProcessError" [r, (kwGet W kw "args")])
    else do
      if popenargs = [] then do
        fail W "IndexError" (cs "tuple index out of range")
      else do
        raise (W.exc "CalledProcessError" [r, (popenargs.headD W.none)])
/-- does not check the status -/
def checkOutput_w1 : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  if kwHas kw "stdout" = true then do
    fail W "ValueError" (cs "stdout argument not allowed, it will be overridden.")
  else do
    if kwHas kw "check" = true then do
      fail W "ValueError" (cs "check argument not allowed, it will be overridden.")
    else do
      let kw ← withInput W kw
      let r ← W.call "run(*_, stdout=_, timeout=_, check=_, **_)" [(W.tup popenargs), (W.int (-1)), timeout, (W.bool false), (dctS W kw)]
      W.attr "stdout" r
/-- passes `input=None` on, so that the child reads from the terminal -/
def checkOutput_w2 : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  if kwHas kw "stdout" = true then do
    fail W "ValueError" (cs "stdout argument not allowed, it will be overridden.")
  else do
    if kwHas kw "check" = true then do
      fail W "ValueError" (cs "check argument not allowed, it will be overridden.")
    else do
      let r ← W.call "run(*_, stdout=_, timeout=_, check=_, **_)" [(W.tup popenargs), (W.int (-1)), timeout, (W.bool true), (dctS W kw)]
      W.attr "stdout" r
/-- its part `emptyFor` -/
def checkOutput_w3_emptyFor (kw : List (String × O)) : M U O O := do
  let b ← W.truth (kwGet W kw "universal_newlines")
  if b = true then do
    return W.glob "b''"
  else do
    let b ← W.truth (kwGet W kw "text")
    if b = true then do
      return W.glob "b''"
    else do
      let b ← W.truth (kwGet W kw "encoding")
      if b = true then do
        return W.glob "b''"
      else do
        let b ← W.truth (kwGet W kw "errors")
        if b = true then do
          return W.glob "b''"
        else do
          return W.glob "b''"
/-- its part `withInput` -/
def checkOutput_w3_withInput (kw : List (String × O)) : M U O (List (String × O)) := do
  if (kwHas kw "input" = true ∧ W.isNone (kwGet W kw "input") = true) then do
    let e ← checkOutput_w3_emptyFor W kw
    return (kwSet kw "input" e)
  else do
    return kw
/-- gives the empty bytes in text mode too -/
def checkOutput_w3 : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  if kwHas kw "stdout" = true then do
    fail W "ValueError" (cs "stdout argument not allowed, it will be overridden.")
  else do
    if kwHas kw "check" = true then do
      fail W "ValueError" (cs "check argument not allowed, it will be overridden.")
    else do
      let kw ← checkOutput_w3_withInput W kw
      let r ← W.call "run(*_, stdout=_, timeout=_, check=_, **_)" [(W.tup popenargs), (W.int (-1)), timeout, (W.bool true), (dctS W kw)]
      W.attr "stdout" r
/-- exchanges the two outputs -/
def doneInit_w1 : O × O × O × Option O × Option O → M U O Unit := fun (self, args, returncode, stdout', stderr') => do
  let stdout := stdout'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "args" self args
  W.setattr "returncode" self returncode
  W.setattr "stdout" self stderr
  W.setattr "stderr" self stdout
  return ()
/-- stores the output as `output` -/
def doneInit_w2 : O × O × O × Option O × Option O → M U O Unit := fun (self, args, returncode, stdout', stderr') => do
  let stdout := stdout'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "args" self args
  W.setattr "returncode" self returncode
  W.setattr "output" self stdout
  W.setattr "stderr" self stderr
  return ()
/-- leaves out the error output -/
def doneRepr_w1 : O → M U O O := fun self => do
  let v ← W.attr "args" self
  let a ← W.call "_.format(_)" [(W.s "args={!r}"), v]
  let v ← W.attr "returncode" self
  let r ← W.call "_.format(_)" [(W.s "returncode={!r}"), v]
  let l ← oneMore W [a, r] self ("stdout") ("stdout={!r}")
  let t ← W.call "type(_)" [self]
  let t ← W.attr "__name__" t
  let j ← W.call "_.join(_)" [(W.s ", "), (W.lst l)]
  W.call "_.format(_, _)" [(W.s "{}({})"), t, j]
/-- its part `oneMore` -/
def doneRepr_w2_oneMore (l : List O) (self : O) (what : String) (form : String) : M U O (List O) := do
  let v ← W.attr what self
  if W.isNone v = false then do
    return l
  else do
    let v ← W.attr what self
    let t ← W.call "_.format(_)" [(W.s form), v]
    return (l ++ [t])
/-- writes `stdout=None` too -/
def doneRepr_w2 : O → M U O O := fun self => do
  let v ← W.attr "args" self
  let a ← W.call "_.format(_)" [(W.s "args={!r}"), v]
  let v ← W.attr "returncode" self
  let r ← W.call "_.format(_)" [(W.s "returncode={!r}"), v]
  let l ← doneRepr_w2_oneMore W [a, r] self ("stdout") ("stdout={!r}")
  let l ← doneRepr_w2_oneMore W l self ("stderr") ("stderr={!r}")
  let t ← W.call "type(_)" [self]
  let t ← W.attr "__name__" t
  let j ← W.call "_.join(_)" [(W.s ", "), (W.lst l)]
  W.call "_.format(_, _)" [(W.s "{}({})"), t, j]
/-- takes only a positive status for a failure -/
def checkReturncode_w1 : O → M U O Unit := fun self => do
  let r ← W.attr "returncode" self
  let b ← W.test "_ > _" [r, (W.int 0)]
  if b = false then do
    return ()
  else do
    let r ← W.attr "returncode" self
    let a ← W.attr "args" self
    let o ← W.attr "stdout" self
    let e ← W.attr "stderr" self
    raise (W.exc "CalledProcessError" [r, a, o, e])
/-- leaves the outputs out of the exception -/
def checkReturncode_w2 : O → M U O Unit := fun self => do
  let r ← W.attr "returncode" self
  let b ← W.truth r
  if b = false then do
    return ()
  else do
    let r ← W.attr "returncode" self
    let a ← W.attr "args" self
    let o ← W.attr "stdout" self
    let e ← W.attr "stderr" self
    raise (W.exc "CalledProcessError" [r, a])
/-- exchanges the outputs -/
def checkReturncode_w3 : O → M U O Unit := fun self => do
  let r ← W.attr "returncode" self
  let b ← W.truth r
  if b = false then do
    return ()
  else do
    let r ← W.attr "returncode" self
    let a ← W.attr "args" self
    let o ← W.attr "stdout" self
    let e ← W.attr "stderr" self
    raise (W.exc "CalledProcessError" [r, a, e, o])
/-- its part `runBlock` -/
def runIt_w1_runBlock (p : O) (input : O) (timeout : O) (check : O) : M U O (O × (O × O)) := do
  let o ← runTalk W p input timeout
  let r ← W.call "_.poll()" [p]
  let b := true
  if b = false then do
    return (r, o)
  else do
    let b ← W.truth r
    if b = false then do
      return (r, o)
    else do
      let a ← W.attr "args" p
      raise (W.exc "CalledProcessError" [r, a, (dctS W [("output", o.1), ("stderr", o.2)])])
/-- checks the status always -/
def runIt_w1 : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
  let input := input'.getD W.none
  let capture := capture'.getD (W.bool false)
  let timeout := timeout'.getD W.none
  let check := check'.getD (W.bool false)
  let kw ← runInput W input kw
  let kw ← runCapture W capture kw
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun q => do
    let r ← runIt_w1_runBlock W q input timeout check
    return (q, r)
  let a ← W.attr "args" r.1
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]
/-- its part `runBlock` -/
def runIt_w2_runBlock (p : O) (input : O) (timeout : O) (check : O) : M U O (O × (O × O)) := do
  let o ← runTalk W p input timeout
  let r ← W.call "_.poll()" [p]
  let b ← W.truth check
  if b = false then do
    return (r, o)
  else do
    let b ← W.truth r
    if b = false then do
      return (r, o)
    else do
      let a ← W.attr "args" p
      raise (W.exc "CalledProcessError" [r, a, (dctS W [("output", W.none), ("stderr", o.2)])])
/-- leaves the output out of the exception -/
def runIt_w2 : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
  let input := input'.getD W.none
  let capture := capture'.getD (W.bool false)
  let timeout := timeout'.getD W.none
  let check := check'.getD (W.bool false)
  let kw ← runInput W input kw
  let kw ← runCapture W capture kw
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun q => do
    let r ← runIt_w2_runBlock W q input timeout check
    return (q, r)
  let a ← W.attr "args" r.1
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]
/-- its part `runTalk` -/
def runIt_w3_runTalk (p : O) (input : O) (timeout : O) : M U O (O × O) := do
  tryX (do
    let r ← W.call "_.communicate(_, timeout=_)" [p, input, timeout]
    W.pair r) (onOr W "TimeoutExpired" (fun e => do
    do_ W "_.kill()" [p]
    raise e) fun e => do
    do_ W "_.kill()" [p]
    raise e)
/-- its part `runBlock` -/
def runIt_w3_runBlock (p : O) (input : O) (timeout : O) (check : O) : M U O (O × (O × O)) := do
  let o ← runIt_w3_runTalk W p input timeout
  let r ← W.call "_.poll()" [p]
  let b ← W.truth check
  if b = false then do
    return (r, o)
  else do
    let b ← W.truth r
    if b = false then do
      return (r, o)
    else do
      let a ← W.attr "args" p
      raise (W.exc "CalledProcessError" [r, a, (dctS W [("output", o.1), ("stderr", o.2)])])
/-- does not wait after the timeout, so that `__exit__` waits for the pipes -/
def runIt_w3 : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
  let input := input'.getD W.none
  let capture := capture'.getD (W.bool false)
  let timeout := timeout'.getD W.none
  let check := check'.getD (W.bool false)
  let kw ← runInput W input kw
  let kw ← runCapture W capture kw
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun q => do
    let r ← runIt_w3_runBlock W q input timeout check
    return (q, r)
  let a ← W.attr "args" r.1
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]
/-- its part `runInput` -/
def runIt_w4_runInput (input : O) (kw : List (String × O)) : M U O (List (String × O)) := do
  if W.isNone input = true then do
    return kw
  else do
    if W.isNone (kwGet W kw "stdin") = false then do
      return kw
    else do
      return (kwSet kw "stdin" (W.int (-1)))
/-- takes `stdin` and `input` together -/
def runIt_w4 : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
  let input := input'.getD W.none
  let capture := capture'.getD (W.bool false)
  let timeout := timeout'.getD W.none
  let check := check'.getD (W.bool false)
  let kw ← runIt_w4_runInput W input kw
  let kw ← runCapture W capture kw
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun q => do
    let r ← runBlock W q input timeout check
    return (q, r)
  let a ← W.attr "args" r.1
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]
/-- its part `runTalk` -/
def runIt_w5_runTalk (p : O) (input : O) (timeout : O) : M U O (O × O) := do
  tryX (do
    let r ← W.call "_.communicate(_, timeout=_)" [p, input, timeout]
    W.pair r) (onOr W "TimeoutExpired" (fun e => do
    do_ W "_.kill()" [p]
    do_ W "_.wait()" [p]
    raise e) fun e => do
    do_ W "_.poll()" [p]
    raise e)
/-- its part `runBlock` -/
def runIt_w5_runBlock (p : O) (input : O) (timeout : O) (check : O) : M U O (O × (O × O)) := do
  let o ← runIt_w5_runTalk W p input timeout
  let r ← W.call "_.poll()" [p]
  let b ← W.truth check
  if b = false then do
    return (r, o)
  else do
    let b ← W.truth r
    if b = false then do
      return (r, o)
    else do
      let a ← W.attr "args" p
      raise (W.exc "CalledProcessError" [r, a, (dctS W [("output", o.1), ("stderr", o.2)])])
/-- asks the child whether it has ended in place of killing it, when it is interrupted -/
def runIt_w5 : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
  let input := input'.getD W.none
  let capture := capture'.getD (W.bool false)
  let timeout := timeout'.getD W.none
  let check := check'.getD (W.bool false)
  let kw ← runInput W input kw
  let kw ← runCapture W capture kw
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun q => do
    let r ← runIt_w5_runBlock W q input timeout check
    return (q, r)
  let a ← W.attr "args" r.1
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]
/-- exchanges the two outputs in the result -/
def runIt_w6 : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
  let input := input'.getD W.none
  let capture := capture'.getD (W.bool false)
  let timeout := timeout'.getD W.none
  let check := check'.getD (W.bool false)
  let kw ← runInput W input kw
  let kw ← runCapture W capture kw
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun q => do
    let r ← runBlock W q input timeout check
    return (q, r)
  let a ← W.attr "args" r.1
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.2, r.2.2.1]
end
end PyLean.CoreLibs.SubprocMod
