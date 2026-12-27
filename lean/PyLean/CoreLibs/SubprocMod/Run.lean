import PyLean.CoreLibs.SubprocMod.Base

/-! Lib/subprocess.py:137-812, CPython 3.15.2: the exceptions, the small helpers, `call`, `check_call`, `check_output`, `CompletedProcess`, `run`, `getstatusoutput` and `getoutput`, over the world of steps -/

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

/-- Lib/subprocess.py:139-143 -/
def errInit : O × O × O × Option O × Option O → M U O Unit := fun (self, returncode, cmd, output', stderr') => do
  let output := output'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "returncode" self returncode
  W.setattr "cmd" self cmd
  W.setattr "output" self output
  W.setattr "stderr" self stderr
  return ()
/-- Is `returncode` an int, and then less than 0? -/
def isSignal (self : O) : M U O Bool := do
  let r ← W.attr "returncode" self
  let b ← W.test "isinstance(_, int)" [r]
  if b = false then do
    return false
  else do
    let r ← W.attr "returncode" self
    W.test "_ < _" [r, (W.int 0)]
/-- Lib/subprocess.py:145-155 -/
def errStr : O → M U O O := fun self => do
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
      let r ← W.call "-_" [r]
      let t ← W.text c
      let u ← W.text r
      return W.str (cs "Command '" ++ t ++ cs "' died with unknown signal " ++ u ++ cs "."))
/-- Lib/subprocess.py:158-160 -/
def errStdout : O → M U O O := fun self => do
  W.attr "output" self
/-- Lib/subprocess.py:163-166 -/
def errStdoutSet : O × O → M U O Unit := fun (self, value) => do
  W.setattr "output" self value
  return ()
/-- Lib/subprocess.py:176-180 -/
def timeInit : O × O × O × Option O × Option O → M U O Unit := fun (self, cmd, timeout, output', stderr') => do
  let output := output'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "cmd" self cmd
  W.setattr "timeout" self timeout
  W.setattr "output" self output
  W.setattr "stderr" self stderr
  return ()
/-- Lib/subprocess.py:182-184 -/
def timeStr : O → M U O O := fun self => do
  let c ← W.attr "cmd" self
  let t ← W.text c
  let r ← W.attr "timeout" self
  let u ← W.text r
  return W.str (cs "Command '" ++ t ++ cs "' timed out after " ++ u ++ cs " seconds")
/-- Lib/subprocess.py:187-188 -/
def timeStdout : O → M U O O := fun self => do
  W.attr "output" self
/-- Lib/subprocess.py:191-194 -/
def timeStdoutSet : O × O → M U O Unit := fun (self, value) => do
  W.setattr "output" self value
  return ()
/-- Lib/subprocess.py:350-361 -/
def cleanupActive (n : Nat) : Unit → M U O Unit := fun _ => do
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
          return ()) (on W "ValueError" fun e => do
          return ())
    return ()
/-- Lib/subprocess.py:368-372 -/
def deadlineRemaining : O → M U O O := fun endtime => do
  if W.isNone endtime = true then do
    return W.none
  else do
    let t ← W.call "_time()" []
    W.call "_ - _" [endtime, t]
/-- Lib/subprocess.py:375-384 -/
def flushStdin : O → M U O Unit := fun stdin => do
  tryX (do
    do_ W "_.flush()" [stdin]
    return ()) (on2 W "BrokenPipeError" (fun e => do
    return ()) "ValueError" fun e => do
    let c ← W.attr "closed" stdin
    let b ← W.truth c
    if b = false then do
      raise e
    else do
      return ())
/-- Lib/subprocess.py:387-398 -/
def makeInputView : O → M U O O := fun data => do
  let b ← W.truth data
  if b = false then do
    return W.none
  else do
    let b ← W.test "isinstance(_, memoryview)" [data]
    if b = true then do
      W.call "_.cast(_)" [data, (W.s "b")]
    else do
      W.call "memoryview(_)" [data]
/-- Lib/subprocess.py:401-404 -/
def translate : O × O × O → M U O O := fun (data, encoding, errors) => do
  let d ← W.call "_.decode(_, _)" [data, encoding, errors]
  let d ← W.call "_.replace(_, _)" [d, (W.s "\r\n"), (W.s "\n")]
  W.call "_.replace(_, _)" [d, (W.s "\r"), (W.s "\n")]
/-- `check_output` of the command with `shell=True`, `text=True`, `stderr=STDOUT`, the encoding and the errors -/
def shellCheck (cmd : O) (encoding : O) (errors : O) : M U O O := do
  W.call "check_output(_, shell=_, text=_, stderr=_, encoding=_, errors=_)" [cmd, (W.bool true), (W.bool true), (W.int (-2)), encoding, errors]
/-- Lib/subprocess.py:770-800 -/
def getStatusOutput : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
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
  if b = false then do
    return (W.tup [r.2, r.1])
  else do
    let d ← W.call "_[:_]" [r.1, (W.int (-1))]
    return (W.tup [r.2, d])
/-- Lib/subprocess.py:802-812 -/
def getOutput : O × Option O × Option O → M U O O := fun (cmd, encoding', errors') => do
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let r ← W.call "getstatusoutput(_, encoding=_, errors=_)" [cmd, encoding, errors]
  W.call "_[_]" [r, (W.int 1)]
/-- Lib/subprocess.py:502-516 -/
def callIt : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  let p ← W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]
  let r ← withE W p fun p => do
    tryX (do
      W.call "_.wait(timeout=_)" [p, timeout]) (onAll fun e => do
      do_ W "_.kill()" [p]
      raise e)
  return r
/-- Lib/subprocess.py:519-535 -/
def checkCall : (List O) × (List (String × O)) → M U O O := fun (popenargs, kw) => do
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
        raise (W.exc "CalledProcessError" [r, (popenargs.headD W.none)])
/-- `''` if one of `universal_newlines`, `text`, `encoding` and `errors` is true, asked in this order until one is; else `b''` -/
def emptyFor (kw : List (String × O)) : M U O O := do
  let b ← W.truth (kwGet W kw "universal_newlines")
  if b = true then do
    return (W.s "")
  else do
    let b ← W.truth (kwGet W kw "text")
    if b = true then do
      return (W.s "")
    else do
      let b ← W.truth (kwGet W kw "encoding")
      if b = true then do
        return (W.s "")
      else do
        let b ← W.truth (kwGet W kw "errors")
        if b = true then do
          return (W.s "")
        else do
          return W.glob "b''"
/-- The keywords, with the empty input for an `input` that is None -/
def withInput (kw : List (String × O)) : M U O (List (String × O)) := do
  if (kwHas kw "input" = true ∧ W.isNone (kwGet W kw "input") = true) then do
    let e ← emptyFor W kw
    return (kwSet kw "input" e)
  else do
    return kw
/-- Lib/subprocess.py:538-588 -/
def checkOutput : (List O) × Option O × (List (String × O)) → M U O O := fun (popenargs, timeout', kw) => do
  let timeout := timeout'.getD W.none
  if kwHas kw "stdout" = true then do
    fail W "ValueError" (cs "stdout argument not allowed, it will be overridden.")
  else do
    if kwHas kw "check" = true then do
      fail W "ValueError" (cs "check argument not allowed, it will be overridden.")
    else do
      let kw ← withInput W kw
      let r ← W.call "run(*_, stdout=_, timeout=_, check=_, **_)" [(W.tup popenargs), (W.int (-1)), timeout, (W.bool true), (dctS W kw)]
      W.attr "stdout" r
/-- Lib/subprocess.py:602-606 -/
def doneInit : O × O × O × Option O × Option O → M U O Unit := fun (self, args, returncode, stdout', stderr') => do
  let stdout := stdout'.getD W.none
  let stderr := stderr'.getD W.none
  W.setattr "args" self args
  W.setattr "returncode" self returncode
  W.setattr "stdout" self stdout
  W.setattr "stderr" self stderr
  return ()
/-- The list, with one text more if the attribute is not None: the format filled with the attribute, which is read again -/
def oneMore (l : List O) (self : O) (what : String) (form : String) : M U O (List O) := do
  let v ← W.attr what self
  if W.isNone v = true then do
    return l
  else do
    let v ← W.attr what self
    let t ← W.call "_.format(_)" [(W.s form), v]
    return (l ++ [t])
/-- Lib/subprocess.py:608-615 -/
def doneRepr : O → M U O O := fun self => do
  let v ← W.attr "args" self
  let a ← W.call "_.format(_)" [(W.s "args={!r}"), v]
  let v ← W.attr "returncode" self
  let r ← W.call "_.format(_)" [(W.s "returncode={!r}"), v]
  let l ← oneMore W [a, r] self ("stdout") ("stdout={!r}")
  let l ← oneMore W l self ("stderr") ("stderr={!r}")
  let t ← W.call "type(_)" [self]
  let t ← W.attr "__name__" t
  let j ← W.call "_.join(_)" [(W.s ", "), (W.lst l)]
  W.call "_.format(_, _)" [(W.s "{}({})"), t, j]
/-- Lib/subprocess.py:620-624 -/
def checkReturncode : O → M U O Unit := fun self => do
  let r ← W.attr "returncode" self
  let b ← W.truth r
  if b = false then do
    return ()
  else do
    let r ← W.attr "returncode" self
    let a ← W.attr "args" self
    let o ← W.attr "stdout" self
    let e ← W.attr "stderr" self
    raise (W.exc "CalledProcessError" [r, a, o, e])
/-- Without input the keywords as they are. Else `stdin` must be missing or None, and becomes PIPE. -/
def runInput (input : O) (kw : List (String × O)) : M U O (List (String × O)) := do
  if W.isNone input = true then do
    return kw
  else do
    if W.isNone (kwGet W kw "stdin") = false then do
      fail W "ValueError" (cs "stdin and input arguments may not both be used.")
    else do
      return (kwSet kw "stdin" (W.int (-1)))
/-- With `capture_output` both `stdout` and `stderr` must be missing or None, and become PIPE. -/
def runCapture (capture : O) (kw : List (String × O)) : M U O (List (String × O)) := do
  let b ← W.truth capture
  if b = false then do
    return kw
  else do
    if (W.isNone (kwGet W kw "stdout") = false ∨ W.isNone (kwGet W kw "stderr") = false) then do
      fail W "ValueError" (cs "stdout and stderr arguments may not be used with capture_output.")
    else do
      return (kwSet (kwSet kw "stdout" (W.int (-1))) "stderr" (W.int (-1)))
/-- `communicate(input, timeout=timeout)`, whose value is unpacked into two. After a TimeoutExpired the child is killed and waited for, after any other exception it is killed, and the exception goes on. -/
def runTalk (p : O) (input : O) (timeout : O) : M U O (O × O) := do
  tryX (do
    let r ← W.call "_.communicate(_, timeout=_)" [p, input, timeout]
    W.pair r) (onOr W "TimeoutExpired" (fun e => do
    do_ W "_.kill()" [p]
    do_ W "_.wait()" [p]
    raise e) fun e => do
    do_ W "_.kill()" [p]
    raise e)
/-- The two outputs and then `poll()`, the status. If `check` and the status are true, a CalledProcessError with the status, the `args` of the process, and both outputs as keywords -/
def runBlock (p : O) (input : O) (timeout : O) (check : O) : M U O (O × (O × O)) := do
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
      raise (W.exc "CalledProcessError" [r, a, (dctS W [("output", o.1), ("stderr", o.2)])])
/-- Lib/subprocess.py:627-694 -/
def runIt : (List O) × Option O × Option O × Option O × Option O × (List (String × O)) → M U O O := fun (popenargs, input', capture', timeout', check', kw) => do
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
  W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]
end
end PyLean.CoreLibs.SubprocMod
