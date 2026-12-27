import PyLean.CoreLibs.SubprocMod.Popen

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

/-- `<`, the text of the name of the class, `: returncode: `, the text of `returncode`, ` args: `, the repr of `args`, `>`. If that has over 80 characters, the first 76 and `...>`. -/
def PopenReprIs (a : O) (s : U) (k : T → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "__class__" self; after c := W.attr "__name__" c; after t := W.text c; after r := W.attr "returncode" self; after u := W.text r; after g := W.attr "args" self;
  after v := W.repr g; let w := cs "<" ++ t ++ cs ": returncode: " ++ u ++ cs " args: " ++ v ++ cs ">"
  if w.length > 80 then
    gives (w.take 76 ++ cs "...>")
  else
  gives w
theorem popenRepr_only : Only (fun a s R => PopenReprIs W a s (Ret R) (Err R)) (popenRepr W) := by same_p popenRepr PopenReprIs []
/-- `text_mode` -/
def UniversalNewlinesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  Go h (W.attr "text_mode" self) s k
theorem universalNewlines_only : Only (fun a s R => UniversalNewlinesIs W a s (Ret R) (Err R)) (universalNewlines W) := by same_p universalNewlines UniversalNewlinesIs []
/-- `text_mode` becomes the truth of the value. -/
def UniversalNewlinesSetIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let value := a.2
  after b := W.truth value; put "text_mode" self (W.bool b); gives ()
theorem universalNewlinesSet_only : Only (fun a s R => UniversalNewlinesSetIs W a s (Ret R) (Err R)) (universalNewlinesSet W) := by same_p universalNewlinesSet UniversalNewlinesSetIs []
/-- The function `_translate_newlines` of the module with the data, the encoding and the errors; `self` is not looked at. -/
def PopenTranslateIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let data := a.2.1; let encoding := a.2.2.1; let errors := a.2.2.2
  Go h (W.call "_translate_newlines(_, _, _)" [data, encoding, errors]) s k
theorem popenTranslate_only : Only (fun a s R => PopenTranslateIs W a s (Ret R) (Err R)) (popenTranslate W) := by same_p popenTranslate PopenTranslateIs []
/-- The object itself; no step is made. The body is constant. -/
def PopenEnterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let _ := W
  gives self
theorem popenEnter_only : Only (fun a s R => PopenEnterIs W a s (Ret R) (Err R)) (popenEnter W) := by same_p popenEnter PopenEnterIs []
/-- If the attribute is true, it is read again and closed. -/
def CloseIfIs (h : O → U → Prop) (self : O) (name : String) (s : U) (k : Unit → U → Prop) : Prop :=
  after f := W.attr name self; after b := W.truth f; if b = false then
    gives ()
  else
  after f := W.attr name self; then! W.call "_.close()" [f]; gives ()
theorem closeIf_is {h : O → U → Prop} {self : O} {name : String} {s : U} {k : Unit → U → Prop} : Tries (closeIf W self name s) k h ↔ CloseIfIs W h self name s k := by
  part_p closeIf CloseIfIs []
/-- Without a KeyboardInterrupt, `wait()`. With one: if `_sigint_wait_secs` is over 0, `_wait` for this time, where a TimeoutExpired is ignored; and then it is set to 0. -/
def ExitWaitIs (h : O → U → Prop) (self : O) (t : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ == _" [t, (W.glob "KeyboardInterrupt")]; if b = false then
    then! W.call "_.wait()" [self]; gives ()
  else
  after x := W.attr "_sigint_wait_secs" self; after b := W.test "_ > _" [x, (W.int 0)]; let k := fun u (s : U) => (
    put "_sigint_wait_secs" self (W.int 0); gives () : Prop)
  if b = false then
    gives ()
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "TimeoutExpired" e = true then
      gives ()
    else h e s : Prop)
  after x := W.attr "_sigint_wait_secs" self; then! W.call "_._wait(timeout=_)" [self, x]; gives ()
theorem exitWait_is {h : O → U → Prop} {self : O} {t : O} {s : U} {k : Unit → U → Prop} : Tries (exitWait W self t s) k h ↔ ExitWaitIs W h self t s k := by
  part_p exitWait ExitWaitIs []
/-- `stdout` and then `stderr` is closed if it is true; an exception of this goes on at once, without a wait. Then `stdin` is closed if it is true, and after that, also if it raises, comes the wait: if the class of the exception of the block is equal to KeyboardInterrupt, `_wait` for `_sigint_wait_secs` if that is over 0, where a TimeoutExpired is ignored, and it becomes 0; else `wait()`. The result is None, so an exception of the block goes on. -/
def PopenExitIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let exc_type := a.2.1; let value := a.2.2.1; let traceback := a.2.2.2
  CloseIfIs W h self ("stdout") s fun _ s =>
  CloseIfIs W h self ("stderr") s fun _ s =>
  let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    ExitWaitIs W h self exc_type s fun _ s =>
    gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    ExitWaitIs W h self exc_type s fun _ s =>
    gives () : Prop)
  CloseIfIs W h self ("stdin") s fun _ s =>
  gives ()
theorem popenExit_only : Only (fun a s R => PopenExitIs W a s (Ret R) (Err R)) (popenExit W) := by same_p popenExit PopenExitIs [closeIf_is, exitWait_is]
/-- A ResourceWarning `subprocess <pid> is still running` with the process as its source, if `returncode` is None -/
def WarnRunningIs (h : O → U → Prop) (self : O) (warn : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after r := W.attr "returncode" self; if W.isNone r = false then
    gives ()
  else
  after p := W.attr "pid" self; after t := W.call "_ % _" [(W.s "subprocess %s is still running"), p]; then! W.call "_(_, _, source=_)" [warn, t, (W.glob "ResourceWarning"), self]; gives ()
theorem warnRunning_is {h : O → U → Prop} {self : O} {warn : O} {s : U} {k : Unit → U → Prop} : Tries (warnRunning W self warn s) k h ↔ WarnRunningIs W h self warn s k := by
  part_p warnRunning WarnRunningIs []
/-- Nothing if `_child_created` is false. If `returncode` is None, a ResourceWarning `subprocess <pid> is still running` with the process as its source. In both cases `_internal_poll(_deadstate=_maxsize)`; if `returncode` is None after that and `_active` is not, the process is appended to `_active`. -/
def PopenDelIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let maxsize := a.2.1.getD (W.glob "sys.maxsize"); let warn := a.2.2.getD (W.glob "warnings.warn")
  after c := W.attr "_child_created" self; after b := W.truth c; if b = false then
    gives ()
  else
  WarnRunningIs W h self warn s fun _ s =>
  then! W.call "_._internal_poll(_deadstate=_)" [self, maxsize]; after r := W.attr "returncode" self; if W.isNone r = false then
    gives ()
  else
  after a := W.call "_active" []; if W.isNone a = true then
    gives ()
  else
  then! W.call "_active.append(_)" [self]; gives ()
theorem popenDel_only : Only (fun a s R => PopenDelIs W a s (Ret R) (Err R)) (popenDel W) := by same_p popenDel PopenDelIs [warnRunning_is]
/-- If there is no `_devnull`, `os.devnull` is opened for reading and writing and stored as `_devnull`. The result is `_devnull`. -/
def GetDevnullIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after b := W.test "hasattr(_, '_devnull')" [self]; let k := fun u (s : U) => (
    Go h (W.attr "_devnull" self) s k : Prop)
  if b = true then
    gives ()
  else
  after d := W.call "os.open(_, _)" [(W.glob "os.devnull"), (W.glob "os.O_RDWR")]; put "_devnull" self d; gives ()
theorem getDevnull_only : Only (fun a s R => GetDevnullIs W a s (Ret R) (Err R)) (getDevnull W) := by same_p getDevnull GetDevnullIs []
/-- An OSError with the `errno` EINVAL is ignored; else it goes on. -/
def PipeErrorIs (h : O → U → Prop) (e : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after x := W.attr "errno" e; after b := W.test "_ == _" [x, (W.glob "errno.EINVAL")]; if b = true then
    gives ()
  else
  h e s
theorem pipeError_is {h : O → U → Prop} {e : O} {s : U} {k : Unit → U → Prop} : Tries (pipeError W e s) k h ↔ PipeErrorIs W h e s k := by
  part_p pipeError PipeErrorIs []
/-- If the input is true it is written to `stdin`. Then, in each case but an exception that goes on, `stdin` is closed. At both steps a BrokenPipeError is ignored, and any other OSError if its `errno` is equal to EINVAL. -/
def StdinWriteIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let input := a.2
  after b := W.truth input; let k := fun u (s : U) => (
    let h := fun (e : O) (s : U) => (
      if W.isExc "BrokenPipeError" e = true then
        gives ()
      else if W.isExc "OSError" e = true then
        PipeErrorIs W h e s k
      else h e s : Prop)
    after f := W.attr "stdin" self; then! W.call "_.close()" [f]; gives () : Prop)
  if b = false then
    gives ()
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "BrokenPipeError" e = true then
      gives ()
    else if W.isExc "OSError" e = true then
      PipeErrorIs W h e s k
    else h e s : Prop)
  after f := W.attr "stdin" self; then! W.call "_.write(_)" [f, input]; gives ()
theorem stdinWrite_only : Only (fun a s R => StdinWriteIs W a s (Ret R) (Err R)) (stdinWrite W) := by same_p stdinWrite StdinWriteIs [pipeError_is]
/-- `l.count(None)`: an item counts if it is None or, by `==`, equal to it. -/
def CountNoneIs (h : O → U → Prop) (l : List O) (s : U) (k : Nat → U → Prop) : Prop :=
  Each (fun c x s k =>
    if W.isNone x = true then
      gives (c + 1)
    else
    after b := W.test "_ == _" [x, W.none]; if b = true then
      gives (c + 1)
    else
    gives c) l 0 s fun c s =>
  gives c
theorem countNone_is {h : O → U → Prop} {l : List O} {s : U} {k : Nat → U → Prop} : Tries (countNone W l s) k h ↔ CountNoneIs W h l s k := by
  part_p countNone CountNoneIs []
/-- With `stdin` true, `_stdin_write` of the input. Else with `stdout` true, all is read from it and it is closed; else the same for `stderr`. -/
def OnePipeIs (h : O → U → Prop) (self : O) (input : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  after f := W.attr "stdin" self; after b := W.truth f; if b = true then
    then! W.call "_._stdin_write(_)" [self, input]; gives (W.none, W.none)
  else
  after f := W.attr "stdout" self; after b := W.truth f; if b = true then
    after f := W.attr "stdout" self; after r := W.call "_.read()" [f]; after f := W.attr "stdout" self; then! W.call "_.close()" [f]; gives (r, W.none)
  else
  after f := W.attr "stderr" self; after b := W.truth f; if b = true then
    after f := W.attr "stderr" self; after r := W.call "_.read()" [f]; after f := W.attr "stderr" self; then! W.call "_.close()" [f]; gives (W.none, r)
  else
  gives (W.none, W.none)
theorem onePipe_is {h : O → U → Prop} {self : O} {input : O} {s : U} {k : (O × O) → U → Prop} : Tries (onePipe W self input s) k h ↔ OnePipeIs W h self input s k := by
  part_p onePipe OnePipeIs []
/-- After a KeyboardInterrupt: `_sigint_wait_secs`, or with a timeout the smaller of it and of what remains, is the time of one more `_wait`, before which `_sigint_wait_secs` becomes 0; a TimeoutExpired is ignored. -/
def InterruptedIs (h : O → U → Prop) (self : O) (timeout : O) (endtime : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after x := W.attr "_sigint_wait_secs" self; let k := fun t (s : U) => (
    put "_sigint_wait_secs" self (W.int 0); let h := fun (e : O) (s : U) => (
      if W.isExc "TimeoutExpired" e = true then
        gives ()
      else h e s : Prop)
    then! W.call "_._wait(timeout=_)" [self, t]; gives () : Prop)
  if W.isNone timeout = true then
    gives x
  else
  after r := W.call "_deadline_remaining(_)" [endtime]; Go h (W.call "min(_, _)" [x, r]) s k
theorem interrupted_is {h : O → U → Prop} {self : O} {timeout : O} {endtime : O} {s : U} {k : Unit → U → Prop} : Tries (interrupted W self timeout endtime s) k h ↔ InterruptedIs W h self timeout endtime s k := by
  part_p interrupted InterruptedIs []
/-- Is there no timeout, has the communication not started, and are two of `stdin`, `stdout` and `stderr` None? -/
def SimpleIs (h : O → U → Prop) (self : O) (timeout : O) (s : U) (k : Bool → U → Prop) : Prop :=
  if W.isNone timeout = false then
    gives false
  else
  after c := W.attr "_communication_started" self; after b := W.truth c; if b = true then
    gives false
  else
  after i := W.attr "stdin" self; after o := W.attr "stdout" self; after x := W.attr "stderr" self; CountNoneIs W h [i, o, x] s fun c s =>
  gives (decide (2 ≤ c))
theorem simple_is {h : O → U → Prop} {self : O} {timeout : O} {s : U} {k : Bool → U → Prop} : Tries (simple W self timeout s) k h ↔ SimpleIs W h self timeout s k := by
  part_p simple SimpleIs [countNone_is]
/-- The time now and the timeout, or None without one -/
def EndOfIs (h : O → U → Prop) (timeout : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone timeout = true then
    gives W.none
  else
  after t := W.call "_time()" []; Go h (W.call "_ + _" [t, timeout]) s k
theorem endOf_is {h : O → U → Prop} {timeout : O} {s : U} {k : O → U → Prop} : Tries (endOf W timeout s) k h ↔ EndOfIs W h timeout s k := by
  part_p endOf EndOfIs []
/-- If the communication has started and the input is true, a ValueError `Cannot send input after starting communication`. Without a timeout, if it has not started and at least two of the three files are None: the input is written, or the one output read to its end and closed; then `wait()`. Else the end time is the time now and the timeout; `_communicate(input, endtime, timeout)`, whose value is unpacked into two. After a KeyboardInterrupt of this one more `_wait` for a short time follows, and the exception goes on. In each case `_communication_started` becomes True. Then `wait` for what remains; a TimeoutExpired of this gets the timeout that was asked for. The result is the pair of the outputs. -/
def PopenCommunicateIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let input := a.2.1.getD W.none; let timeout := a.2.2.getD W.none
  after c := W.attr "_communication_started" self; after b := W.truth c; let k := fun b (s : U) => (
    if b = true then
      raises "ValueError" (cs "Cannot send input after starting communication")
    else
    SimpleIs W h self timeout s fun b s =>
    if b = true then
      OnePipeIs W h self input s fun r s =>
      then! W.call "_.wait()" [self]; gives (W.tup [r.1, r.2])
    else
    EndOfIs W h timeout s fun t s =>
    let k := fun r (s : U) => (
      let h := fun (e : O) (s : U) => (
        if W.isExc "TimeoutExpired" e = true then
          put "timeout" e timeout; h e s
        else h e s : Prop)
      after d := W.call "_deadline_remaining(_)" [t]; then! W.call "_.wait(timeout=_)" [self, d]; gives (W.tup [r.1, r.2]) : Prop)
    let k0 := k
    let h0 := h
    let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
      put "_communication_started" self (W.bool true); gives () : Prop)
    let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
      put "_communication_started" self (W.bool true); gives () : Prop)
    let h := fun (e : O) (s : U) => (
      if W.isExc "KeyboardInterrupt" e = true then
        InterruptedIs W h self timeout t s fun _ s =>
        h e s
      else h e s : Prop)
    after r := W.call "_._communicate(_, _, _)" [self, input, t, timeout]; Go h (W.pair r) s k : Prop)
  if b = false then
    gives false
  else
  Go h (W.truth input) s k
theorem popenCommunicate_only : Only (fun a s R => PopenCommunicateIs W a s (Ret R) (Err R)) (popenCommunicate W) := by same_p popenCommunicate PopenCommunicateIs [simple_is, onePipe_is, endOf_is, interrupted_is]
/-- `_internal_poll()`, which is taken as any step -/
def PopenPollIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  Go h (W.call "_._internal_poll()" [self]) s k
theorem popenPoll_only : Only (fun a s R => PopenPollIs W a s (Ret R) (Err R)) (popenPoll W) := by same_p popenPoll PopenPollIs []
/-- The pieces joined if the list is true, else None -/
def JoinedIs (h : O → U → Prop) (seq : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth seq; if b = false then
    gives W.none
  else
  Go h (W.call "_.join(_)" [(W.glob "b''"), seq]) s k
theorem joined_is {h : O → U → Prop} {seq : O} {s : U} {k : O → U → Prop} : Tries (joined W seq s) k h ↔ JoinedIs W h seq s k := by
  part_p joined JoinedIs []
/-- Nothing without an end time. If the last argument is true, without a look at the clock, or the clock is behind the end time: a TimeoutExpired with `args`, the timeout that was asked for, and as `output` and `stderr` the joined pieces, None for a list without any. -/
def CheckTimeoutIs (a : O × O × O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let endtime := a.2.1; let orig_timeout := a.2.2.1; let stdout_seq := a.2.2.2.1; let stderr_seq := a.2.2.2.2.1; let skip := a.2.2.2.2.2.getD (W.bool false)
  if W.isNone endtime = true then
    gives ()
  else
  after b := W.truth skip; let k := fun b (s : U) => (
    if b = false then
      gives ()
    else
    after c := W.attr "args" self; JoinedIs W h stdout_seq s fun o s =>
    JoinedIs W h stderr_seq s fun e s =>
    h (W.exc "TimeoutExpired" [c, orig_timeout, (dctS W [("output", o), ("stderr", e)])]) s : Prop)
  if b = true then
    gives true
  else
  after t := W.call "_time()" []; Go h (W.test "_ > _" [t, endtime]) s k
theorem checkTimeout_only : Only (fun a s R => CheckTimeoutIs W a s (Ret R) (Err R)) (checkTimeout W) := by same_p checkTimeout CheckTimeoutIs [joined_is]
/-- With a timeout the clock is asked first. `_wait(timeout=timeout)` is the result. After a KeyboardInterrupt of this one more `_wait` for `_sigint_wait_secs`, or with a timeout for the smaller of it and of what remains; before it `_sigint_wait_secs` becomes 0, a TimeoutExpired of it is ignored, and the KeyboardInterrupt goes on. -/
def PopenWaitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2.getD W.none
  EndOfIs W h timeout s fun t s =>
  let h := fun (e : O) (s : U) => (
    if W.isExc "KeyboardInterrupt" e = true then
      InterruptedIs W h self timeout t s fun _ s =>
      h e s
    else h e s : Prop)
  Go h (W.call "_._wait(timeout=_)" [self, timeout]) s k
theorem popenWait_only : Only (fun a s R => PopenWaitIs W a s (Ret R) (Err R)) (popenWait W) := by same_p popenWait PopenWaitIs [endOf_is, interrupted_is]
/-- `os.close` of the end of the child is put on the stack if it and the own end are not -1 and it is not `_devnull`. -/
def CloseOneIs (h : O → U → Prop) (stack : O) (child : O) (own : O) (devnull : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ != _" [child, (W.int (-1))]; if b = false then
    gives ()
  else
  after b := W.test "_ != _" [own, (W.int (-1))]; if b = false then
    gives ()
  else
  after b := W.test "_ != _" [child, devnull]; if b = false then
    gives ()
  else
  then! W.call "_.callback(_, _)" [stack, (W.glob "os.close"), child]; gives ()
theorem closeOne_is {h : O → U → Prop} {stack : O} {child : O} {own : O} {devnull : O} {s : U} {k : Unit → U → Prop} : Tries (closeOne W stack child own devnull s) k h ↔ CloseOneIs W h stack child own devnull s k := by
  part_p closeOne CloseOneIs []
/-- On POSIX: in the block of a `contextlib.ExitStack`, `os.close` is put on the stack for the ends that the child has, of `stdin`, `stdout` and `stderr`: each if it and the own end are not -1 and it is not equal to `_devnull` (None if there is none); then for `_devnull` if it is not None. The stack calls them, the last first, at the end of the block; that is its `__exit__` here. Only after that `_closed_child_pipe_fds` becomes True. -/
def ClosePipeFdsIs (a : O × O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let p2cread := a.2.1; let p2cwrite := a.2.2.1; let c2pread := a.2.2.2.1; let c2pwrite := a.2.2.2.2.1; let errread := a.2.2.2.2.2.1; let errwrite := a.2.2.2.2.2.2
  after d := W.call "getattr(_, '_devnull', _)" [self, W.none]; after c := W.call "contextlib.ExitStack()" []; WithE W h c s (fun u s =>
  put "_closed_child_pipe_fds" self (W.bool true); gives ()) fun stack s k h =>
    CloseOneIs W h stack p2cread p2cwrite d s fun _ s =>
    CloseOneIs W h stack c2pwrite c2pread d s fun _ s =>
    CloseOneIs W h stack errwrite errread d s fun _ s =>
    if W.isNone d = true then
      gives ()
    else
    then! W.call "_.callback(_, _)" [stack, (W.glob "os.close"), d]; gives ()
theorem closePipeFds_only : Only (fun a s R => ClosePipeFdsIs W a s (Ret R) (Err R)) (closePipeFds W) := by same_p closePipeFds ClosePipeFdsIs [closeOne_is]
/-- Each descriptor of the list is closed; an OSError is ignored. -/
def CloseEachIs (n : Nat) (h : O → U → Prop) (l : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Over W h n l () (fun u f s k =>
    let h := fun (e : O) (s : U) => (
      if W.isExc "OSError" e = true then
        gives ()
      else h e s : Prop)
    then! W.call "os.close(_)" [f]; gives ()) s fun u s =>
  gives ()
theorem closeEach_is {n : Nat} {h : O → U → Prop} {l : O} {s : U} {k : Unit → U → Prop} : Tries (closeEach W n l s) k h ↔ CloseEachIs W n h l s k := by
  part_p closeEach CloseEachIs []
/-- A generator for `with`: a new list is yielded. If an exception comes in there, of any class: `_devnull`, if there is one, is appended to the list and deleted; each descriptor of the list is closed, where an OSError is ignored; and the exception goes on. -/
def OnErrorCloserIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after l := W.call "[]" []; let h := fun (e : O) (s : U) => (
    after b := W.test "hasattr(_, '_devnull')" [self]; let k := fun u (s : U) => (
      CloseEachIs W n h l s fun _ s =>
      h e s : Prop)
    if b = false then
      gives ()
    else
    after d := W.attr "_devnull" self; then! W.call "_.append(_)" [l, d]; then! W.call "del _._devnull" [self]; gives () : Prop)
  then! W.call "yield _" [l]; gives ()
theorem onErrorCloser_only (n : Nat) : Only (fun a s R => OnErrorCloserIs W n a s (Ret R) (Err R)) (onErrorCloser W n) := by same_p onErrorCloser OnErrorCloserIs [closeEach_is]
end
end PyLean.CoreLibs.SubprocMod
