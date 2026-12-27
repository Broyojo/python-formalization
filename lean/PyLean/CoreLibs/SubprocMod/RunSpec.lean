import PyLean.CoreLibs.SubprocMod.Run

/-! What these functions of Lib/subprocess.py return, raise, change and call, for every outside -/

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

/-- `returncode`, `cmd`, `output` and `stderr`, the last two None if left out, are stored in this order. -/
def ErrInitIs (a : O × O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let returncode := a.2.1; let cmd := a.2.2.1; let output := a.2.2.2.1.getD W.none; let stderr := a.2.2.2.2.getD W.none
  put "returncode" self returncode; put "cmd" self cmd; put "output" self output; put "stderr" self stderr; gives ()
theorem errInit_only : Only (fun a s R => ErrInitIs W a s (Ret R) (Err R)) (errInit W) := by same_p errInit ErrInitIs []
/-- Is `returncode` an int, and then less than 0? -/
def IsSignalIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after r := W.attr "returncode" self; after b := W.test "isinstance(_, int)" [r]; if b = false then
    gives false
  else
  after r := W.attr "returncode" self; Go h (W.test "_ < _" [r, (W.int 0)]) s k
theorem isSignal_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (isSignal W self s) k h ↔ IsSignalIs W h self s k := by
  part_p isSignal IsSignalIs []
/-- If `returncode` is an int less than 0: `Command '<cmd>' died with <signal>.`, with the text of `cmd` and the repr of `signal.Signals` of the number without its sign; a ValueError of a step of this, as for a number that is no signal, gives `Command '<cmd>' died with unknown signal <number>.` in its place, where both values are read before their texts, and `%d` is taken to be the text, as it is for an int without a `__str__` of its own. Else `Command <cmd> returned non-zero exit status <returncode>.`, with the repr of `cmd` and the text of `returncode`. -/
def ErrStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  IsSignalIs W h self s fun b s =>
  if b = false then
    after c := W.attr "cmd" self; after t := W.repr c; after r := W.attr "returncode" self; after u := W.text r;
    gives (W.str (cs "Command " ++ t ++ cs " returned non-zero exit status " ++ u ++ cs "."))
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "ValueError" e = true then
      after c := W.attr "cmd" self; after r := W.attr "returncode" self; after r := W.call "-_" [r]; after t := W.text c; after u := W.text r;
      gives (W.str (cs "Command '" ++ t ++ cs "' died with unknown signal " ++ u ++ cs "."))
    else h e s : Prop)
  after c := W.attr "cmd" self; after t := W.text c; after r := W.attr "returncode" self; after r := W.call "-_" [r]; after g := W.call "signal.Signals(_)" [r]; after u := W.repr g;
  gives (W.str (cs "Command '" ++ t ++ cs "' died with " ++ u ++ cs "."))
theorem errStr_only : Only (fun a s R => ErrStrIs W a s (Ret R) (Err R)) (errStr W) := by same_p errStr ErrStrIs [isSignal_is]
/-- `output` -/
def ErrStdoutIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  Go h (W.attr "output" self) s k
theorem errStdout_only : Only (fun a s R => ErrStdoutIs W a s (Ret R) (Err R)) (errStdout W) := by same_p errStdout ErrStdoutIs []
/-- `output` becomes the value. -/
def ErrStdoutSetIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let value := a.2
  put "output" self value; gives ()
theorem errStdoutSet_only : Only (fun a s R => ErrStdoutSetIs W a s (Ret R) (Err R)) (errStdoutSet W) := by same_p errStdoutSet ErrStdoutSetIs []
/-- `cmd`, `timeout`, `output` and `stderr`, the last two None if left out, are stored in this order. -/
def TimeInitIs (a : O × O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let cmd := a.2.1; let timeout := a.2.2.1; let output := a.2.2.2.1.getD W.none; let stderr := a.2.2.2.2.getD W.none
  put "cmd" self cmd; put "timeout" self timeout; put "output" self output; put "stderr" self stderr; gives ()
theorem timeInit_only : Only (fun a s R => TimeInitIs W a s (Ret R) (Err R)) (timeInit W) := by same_p timeInit TimeInitIs []
/-- `Command '<cmd>' timed out after <timeout> seconds`, with the texts of both; each is taken right after its attribute is read. -/
def TimeStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "cmd" self; after t := W.text c; after r := W.attr "timeout" self; after u := W.text r; gives (W.str (cs "Command '" ++ t ++ cs "' timed out after " ++ u ++ cs " seconds"))
theorem timeStr_only : Only (fun a s R => TimeStrIs W a s (Ret R) (Err R)) (timeStr W) := by same_p timeStr TimeStrIs []
/-- `output` -/
def TimeStdoutIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  Go h (W.attr "output" self) s k
theorem timeStdout_only : Only (fun a s R => TimeStdoutIs W a s (Ret R) (Err R)) (timeStdout W) := by same_p timeStdout TimeStdoutIs []
/-- `output` becomes the value. -/
def TimeStdoutSetIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let value := a.2
  put "output" self value; gives ()
theorem timeStdoutSet_only : Only (fun a s R => TimeStdoutSetIs W a s (Ret R) (Err R)) (timeStdoutSet W) := by same_p timeStdoutSet TimeStdoutSetIs []
/-- Nothing if `_active` is None. Else, for each item of a copy of the list, `_internal_poll(_deadstate=sys.maxsize)`; if that is not None, the item is removed from the list, which is read again; a ValueError of this, when it is not there any more, is ignored. -/
def CleanupActiveIs (n : Nat) (a : Unit) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after a := W.call "_active" []; if W.isNone a = true then
    gives ()
  else
  after a := W.call "_active" []; after l := W.call "_[:]" [a]; Over W h n l () (fun u inst s k =>
    after r := W.call "_._internal_poll(_deadstate=_)" [inst, (W.glob "sys.maxsize")]; if W.isNone r = true then
      gives ()
    else
    let h := fun (e : O) (s : U) => (
      if W.isExc "ValueError" e = true then
        gives ()
      else h e s : Prop)
    then! W.call "_active.remove(_)" [inst]; gives ()) s fun u s =>
  gives ()
theorem cleanupActive_only (n : Nat) : Only (fun a s R => CleanupActiveIs W n a s (Ret R) (Err R)) (cleanupActive W n) := by same_p cleanupActive CleanupActiveIs []
/-- None for None, and the clock is not read; else the end time minus the time now. -/
def DeadlineRemainingIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let endtime := a
  if W.isNone endtime = true then
    gives W.none
  else
  after t := W.call "_time()" []; Go h (W.call "_ - _" [endtime, t]) s k
theorem deadlineRemaining_only : Only (fun a s R => DeadlineRemainingIs W a s (Ret R) (Err R)) (deadlineRemaining W) := by same_p deadlineRemaining DeadlineRemainingIs []
/-- `flush()`. A BrokenPipeError is ignored; a ValueError only if the file is closed then, else it goes on. -/
def FlushStdinIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let stdin := a
  let h := fun (e : O) (s : U) => (
    if W.isExc "BrokenPipeError" e = true then
      gives ()
    else if W.isExc "ValueError" e = true then
      after c := W.attr "closed" stdin; after b := W.truth c; if b = false then
        h e s
      else
      gives ()
    else h e s : Prop)
  then! W.call "_.flush()" [stdin]; gives ()
theorem flushStdin_only : Only (fun a s R => FlushStdinIs W a s (Ret R) (Err R)) (flushStdin W) := by same_p flushStdin FlushStdinIs []
/-- None for data that are false; a memoryview is cast to bytes, so that its length is the number of bytes; of anything else a memoryview is made. -/
def MakeInputViewIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let data := a
  after b := W.truth data; if b = false then
    gives W.none
  else
  after b := W.test "isinstance(_, memoryview)" [data]; if b = true then
    Go h (W.call "_.cast(_)" [data, (W.s "b")]) s k
  else
  Go h (W.call "memoryview(_)" [data]) s k
theorem makeInputView_only : Only (fun a s R => MakeInputViewIs W a s (Ret R) (Err R)) (makeInputView W) := by same_p makeInputView MakeInputViewIs []
/-- The data are decoded with the encoding and the errors; then `\r\n` becomes `\n`, and after that `\r` becomes `\n`. -/
def TranslateIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let data := a.1; let encoding := a.2.1; let errors := a.2.2
  after d := W.call "_.decode(_, _)" [data, encoding, errors]; after d := W.call "_.replace(_, _)" [d, (W.s "\r\n"), (W.s "\n")];
  Go h (W.call "_.replace(_, _)" [d, (W.s "\r"), (W.s "\n")]) s k
theorem translate_only : Only (fun a s R => TranslateIs W a s (Ret R) (Err R)) (translate W) := by same_p translate TranslateIs []
/-- `check_output` of the command with `shell=True`, `text=True`, `stderr=STDOUT`, the encoding and the errors -/
def ShellCheckIs (h : O → U → Prop) (cmd : O) (encoding : O) (errors : O) (s : U) (k : O → U → Prop) : Prop :=
  Go h (W.call "check_output(_, shell=_, text=_, stderr=_, encoding=_, errors=_)" [cmd, (W.bool true), (W.bool true), (W.int (-2)), encoding, errors]) s k
theorem shellCheck_is {h : O → U → Prop} {cmd : O} {encoding : O} {errors : O} {s : U} {k : O → U → Prop} : Tries (shellCheck W cmd encoding errors s) k h ↔ ShellCheckIs W h cmd encoding errors s k := by
  part_p shellCheck ShellCheckIs []
/-- `check_output(cmd, shell=True, text=True, stderr=STDOUT, encoding=encoding, errors=errors)` gives the data, with 0 as the status; a CalledProcessError gives its `output` and `returncode`; any other exception goes on. If the last character of the data is a line feed, it is cut off, one only. The result is the pair of the status and the data. -/
def GetStatusOutputIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let cmd := a.1; let encoding := a.2.1.getD W.none; let errors := a.2.2.getD W.none
  let k := fun r (s : U) => (
    after l := W.call "_[_:]" [r.1, (W.int (-1))]; after b := W.test "_ == _" [l, (W.s "\n")]; if b = false then
      gives (W.tup [r.2, r.1])
    else
    after d := W.call "_[:_]" [r.1, (W.int (-1))]; gives (W.tup [r.2, d]) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "CalledProcessError" e = true then
      after d := W.attr "output" e; after x := W.attr "returncode" e; gives (d, x)
    else h e s : Prop)
  ShellCheckIs W h cmd encoding errors s fun d s =>
  gives (d, (W.int 0))
theorem getStatusOutput_only : Only (fun a s R => GetStatusOutputIs W a s (Ret R) (Err R)) (getStatusOutput W) := by same_p getStatusOutput GetStatusOutputIs [shellCheck_is]
/-- The second item of what `getstatusoutput` gives for the same arguments -/
def GetOutputIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let cmd := a.1; let encoding := a.2.1.getD W.none; let errors := a.2.2.getD W.none
  after r := W.call "getstatusoutput(_, encoding=_, errors=_)" [cmd, encoding, errors]; Go h (W.call "_[_]" [r, (W.int 1)]) s k
theorem getOutput_only : Only (fun a s R => GetOutputIs W a s (Ret R) (Err R)) (getOutput W) := by same_p getOutput GetOutputIs []
/-- A Popen of the arguments and the keywords, without `timeout`, is entered; its `wait(timeout=timeout)` is the result; after any exception of that, also KeyboardInterrupt, it is killed and the exception goes on. In each outcome its `__exit__` comes last. -/
def CallItIs (a : (List O) × Option O × (List (String × O))) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let popenargs := a.1; let timeout := a.2.1.getD W.none; let kw := a.2.2
  after p := W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]; WithE W h p s (fun r s =>
  gives r) fun p s k h =>
    let h := fun (e : O) (s : U) => (
      then! W.call "_.kill()" [p]; h e s : Prop)
    Go h (W.call "_.wait(timeout=_)" [p, timeout]) s k
theorem callIt_only : Only (fun a s R => CallItIs W a s (Ret R) (Err R)) (callIt W) := by same_p callIt CallItIs []
/-- `call` with all arguments; 0 if its value is false. Else a CalledProcessError with the value and the command: the keyword `args` if it is there and not None, else the first argument by position, without which there is an IndexError. -/
def CheckCallIs (a : (List O) × (List (String × O))) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let popenargs := a.1; let kw := a.2
  after r := W.call "call(*_, **_)" [(W.tup popenargs), (dctS W kw)]; after b := W.truth r; if b = false then
    gives (W.int 0)
  else
  if W.isNone (kwGet W kw "args") = false then
    h (W.exc "CalledProcessError" [r, (kwGet W kw "args")]) s
  else
  if popenargs = [] then
    raises "IndexError" (cs "tuple index out of range")
  else
  h (W.exc "CalledProcessError" [r, (popenargs.headD W.none)]) s
theorem checkCall_only : Only (fun a s R => CheckCallIs W a s (Ret R) (Err R)) (checkCall W) := by same_p checkCall CheckCallIs []
/-- `''` if one of `universal_newlines`, `text`, `encoding` and `errors` is true, asked in this order until one is; else `b''` -/
def EmptyForIs (h : O → U → Prop) (kw : List (String × O)) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth (kwGet W kw "universal_newlines"); if b = true then
    gives (W.s "")
  else
  after b := W.truth (kwGet W kw "text"); if b = true then
    gives (W.s "")
  else
  after b := W.truth (kwGet W kw "encoding"); if b = true then
    gives (W.s "")
  else
  after b := W.truth (kwGet W kw "errors"); if b = true then
    gives (W.s "")
  else
  gives (W.glob "b''")
theorem emptyFor_is {h : O → U → Prop} {kw : List (String × O)} {s : U} {k : O → U → Prop} : Tries (emptyFor W kw s) k h ↔ EmptyForIs W h kw s k := by
  part_p emptyFor EmptyForIs []
/-- The keywords, with the empty input for an `input` that is None -/
def WithInputIs (h : O → U → Prop) (kw : List (String × O)) (s : U) (k : (List (String × O)) → U → Prop) : Prop :=
  if (kwHas kw "input" = true ∧ W.isNone (kwGet W kw "input") = true) then
    EmptyForIs W h kw s fun e s =>
    gives (kwSet kw "input" e)
  else
  gives kw
theorem withInput_is {h : O → U → Prop} {kw : List (String × O)} {s : U} {k : (List (String × O)) → U → Prop} : Tries (withInput W kw s) k h ↔ WithInputIs W h kw s k := by
  part_p withInput WithInputIs [emptyFor_is]
/-- A keyword `stdout`, or else `check`, is a ValueError, `<name> argument not allowed, it will be overridden.` An `input` that is given as None becomes the empty text if one of `universal_newlines`, `text`, `encoding` and `errors` is true, and else the empty bytes. The result is the `stdout` of `run` with the arguments, `stdout=PIPE`, the timeout, `check=True` and the keywords. -/
def CheckOutputIs (a : (List O) × Option O × (List (String × O))) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let popenargs := a.1; let timeout := a.2.1.getD W.none; let kw := a.2.2
  if kwHas kw "stdout" = true then
    raises "ValueError" (cs "stdout argument not allowed, it will be overridden.")
  else
  if kwHas kw "check" = true then
    raises "ValueError" (cs "check argument not allowed, it will be overridden.")
  else
  WithInputIs W h kw s fun kw s =>
  after r := W.call "run(*_, stdout=_, timeout=_, check=_, **_)" [(W.tup popenargs), (W.int (-1)), timeout, (W.bool true), (dctS W kw)]; Go h (W.attr "stdout" r) s k
theorem checkOutput_only : Only (fun a s R => CheckOutputIs W a s (Ret R) (Err R)) (checkOutput W) := by same_p checkOutput CheckOutputIs [withInput_is]
/-- `args`, `returncode`, `stdout` and `stderr`, the last two None if left out, are stored in this order. -/
def DoneInitIs (a : O × O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let args := a.2.1; let returncode := a.2.2.1; let stdout := a.2.2.2.1.getD W.none; let stderr := a.2.2.2.2.getD W.none
  put "args" self args; put "returncode" self returncode; put "stdout" self stdout; put "stderr" self stderr; gives ()
theorem doneInit_only : Only (fun a s R => DoneInitIs W a s (Ret R) (Err R)) (doneInit W) := by same_p doneInit DoneInitIs []
/-- The list, with one text more if the attribute is not None: the format filled with the attribute, which is read again -/
def OneMoreIs (h : O → U → Prop) (l : List O) (self : O) (what : String) (form : String) (s : U) (k : (List O) → U → Prop) : Prop :=
  after v := W.attr what self; if W.isNone v = true then
    gives l
  else
  after v := W.attr what self; after t := W.call "_.format(_)" [(W.s form), v]; gives (l ++ [t])
theorem oneMore_is {h : O → U → Prop} {l : List O} {self : O} {what : String} {form : String} {s : U} {k : (List O) → U → Prop} : Tries (oneMore W l self what form s) k h ↔ OneMoreIs W h l self what form s k := by
  part_p oneMore OneMoreIs []
/-- The name of the class and in parentheses, with `, ` between them, `args=` and `returncode=` with the reprs of the attributes, and `stdout=` and `stderr=` each if it is not None -/
def DoneReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after v := W.attr "args" self; after a := W.call "_.format(_)" [(W.s "args={!r}"), v]; after v := W.attr "returncode" self; after r := W.call "_.format(_)" [(W.s "returncode={!r}"), v];
  OneMoreIs W h [a, r] self ("stdout") ("stdout={!r}") s fun l s =>
  OneMoreIs W h l self ("stderr") ("stderr={!r}") s fun l s =>
  after t := W.call "type(_)" [self]; after t := W.attr "__name__" t; after j := W.call "_.join(_)" [(W.s ", "), (W.lst l)]; Go h (W.call "_.format(_, _)" [(W.s "{}({})"), t, j]) s k
theorem doneRepr_only : Only (fun a s R => DoneReprIs W a s (Ret R) (Err R)) (doneRepr W) := by same_p doneRepr DoneReprIs [oneMore_is]
/-- Nothing if `returncode` is false; else a CalledProcessError with `returncode`, `args`, `stdout` and `stderr`. -/
def CheckReturncodeIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after r := W.attr "returncode" self; after b := W.truth r; if b = false then
    gives ()
  else
  after r := W.attr "returncode" self; after a := W.attr "args" self; after o := W.attr "stdout" self; after e := W.attr "stderr" self; h (W.exc "CalledProcessError" [r, a, o, e]) s
theorem checkReturncode_only : Only (fun a s R => CheckReturncodeIs W a s (Ret R) (Err R)) (checkReturncode W) := by same_p checkReturncode CheckReturncodeIs []
/-- Without input the keywords as they are. Else `stdin` must be missing or None, and becomes PIPE. -/
def RunInputIs (h : O → U → Prop) (input : O) (kw : List (String × O)) (s : U) (k : (List (String × O)) → U → Prop) : Prop :=
  if W.isNone input = true then
    gives kw
  else
  if W.isNone (kwGet W kw "stdin") = false then
    raises "ValueError" (cs "stdin and input arguments may not both be used.")
  else
  gives (kwSet kw "stdin" (W.int (-1)))
theorem runInput_is {h : O → U → Prop} {input : O} {kw : List (String × O)} {s : U} {k : (List (String × O)) → U → Prop} : Tries (runInput W input kw s) k h ↔ RunInputIs W h input kw s k := by
  part_p runInput RunInputIs []
/-- With `capture_output` both `stdout` and `stderr` must be missing or None, and become PIPE. -/
def RunCaptureIs (h : O → U → Prop) (capture : O) (kw : List (String × O)) (s : U) (k : (List (String × O)) → U → Prop) : Prop :=
  after b := W.truth capture; if b = false then
    gives kw
  else
  if (W.isNone (kwGet W kw "stdout") = false ∨ W.isNone (kwGet W kw "stderr") = false) then
    raises "ValueError" (cs "stdout and stderr arguments may not be used with capture_output.")
  else
  gives (kwSet (kwSet kw "stdout" (W.int (-1))) "stderr" (W.int (-1)))
theorem runCapture_is {h : O → U → Prop} {capture : O} {kw : List (String × O)} {s : U} {k : (List (String × O)) → U → Prop} : Tries (runCapture W capture kw s) k h ↔ RunCaptureIs W h capture kw s k := by
  part_p runCapture RunCaptureIs []
/-- `communicate(input, timeout=timeout)`, whose value is unpacked into two. After a TimeoutExpired the child is killed and waited for, after any other exception it is killed, and the exception goes on. -/
def RunTalkIs (h : O → U → Prop) (p : O) (input : O) (timeout : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "TimeoutExpired" e = true then
      then! W.call "_.kill()" [p]; then! W.call "_.wait()" [p]; h e s
    else then! W.call "_.kill()" [p]; h e s : Prop)
  after r := W.call "_.communicate(_, timeout=_)" [p, input, timeout]; Go h (W.pair r) s k
theorem runTalk_is {h : O → U → Prop} {p : O} {input : O} {timeout : O} {s : U} {k : (O × O) → U → Prop} : Tries (runTalk W p input timeout s) k h ↔ RunTalkIs W h p input timeout s k := by
  part_p runTalk RunTalkIs []
/-- The two outputs and then `poll()`, the status. If `check` and the status are true, a CalledProcessError with the status, the `args` of the process, and both outputs as keywords -/
def RunBlockIs (h : O → U → Prop) (p : O) (input : O) (timeout : O) (check : O) (s : U) (k : (O × (O × O)) → U → Prop) : Prop :=
  RunTalkIs W h p input timeout s fun o s =>
  after r := W.call "_.poll()" [p]; after b := W.truth check; if b = false then
    gives (r, o)
  else
  after b := W.truth r; if b = false then
    gives (r, o)
  else
  after a := W.attr "args" p; h (W.exc "CalledProcessError" [r, a, (dctS W [("output", o.1), ("stderr", o.2)])]) s
theorem runBlock_is {h : O → U → Prop} {p : O} {input : O} {timeout : O} {check : O} {s : U} {k : (O × (O × O)) → U → Prop} : Tries (runBlock W p input timeout check s) k h ↔ RunBlockIs W h p input timeout check s k := by
  part_p runBlock RunBlockIs [runTalk_is]
/-- An `input` that is not None asks for a `stdin` that is missing or None, else a ValueError `stdin and input arguments may not both be used.`, and makes it PIPE. If `capture_output` is true, `stdout` and `stderr` must be missing or None, else a ValueError `stdout and stderr arguments may not be used with capture_output.`, and become PIPE. A Popen of the arguments and the keywords is entered; `communicate(input, timeout=timeout)` gives the two outputs. After a TimeoutExpired the child is killed and waited for, after any other exception it is killed, and the exception goes on as it is. Then `poll()` gives the status. If `check` and the status are true, a CalledProcessError with the status, the `args` of the process, and `output` and `stderr`. In each outcome `__exit__` of the Popen follows. The result is a CompletedProcess of `args`, the status and both outputs. -/
def RunItIs (a : (List O) × Option O × Option O × Option O × Option O × (List (String × O))) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let popenargs := a.1; let input := a.2.1.getD W.none; let capture := a.2.2.1.getD (W.bool false); let timeout := a.2.2.2.1.getD W.none; let check := a.2.2.2.2.1.getD (W.bool false); let kw := a.2.2.2.2.2
  RunInputIs W h input kw s fun kw s =>
  RunCaptureIs W h capture kw s fun kw s =>
  after p := W.call "Popen(*_, **_)" [(W.tup popenargs), (dctS W kw)]; WithE W h p s (fun r s =>
  after a := W.attr "args" r.1; Go h (W.call "CompletedProcess(_, _, _, _)" [a, r.2.1, r.2.2.1, r.2.2.2]) s k) fun q s k h =>
    RunBlockIs W h q input timeout check s fun r s =>
    gives (q, r)
theorem runIt_only : Only (fun a s R => RunItIs W a s (Ret R) (Err R)) (runIt W) := by same_p runIt RunItIs [runInput_is, runCapture_is, runBlock_is]
end
end PyLean.CoreLibs.SubprocMod
