import PyLean.CoreLibs.SubprocMod.Posix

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

/-- `os.pipe()`, unpacked into two; both ends are given to the list of those to close after an error. If `pipesize` is over 0 and `fcntl` has F_SETPIPE_SZ, the size of the end for writing is set to it. -/
def NewPipeIs (h : O → U → Prop) (self : O) (err : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  after p := W.call "os.pipe()" []; after p := W.pair p; then! W.call "_.extend(_)" [err, (W.tup [p.1, p.2])]; after z := W.attr "pipesize" self; after b := W.test "_ > _" [z, (W.int 0)];
  if b = false then
    gives p
  else
  after b := W.test "hasattr(_, 'F_SETPIPE_SZ')" [(W.glob "fcntl")]; if b = false then
    gives p
  else
  after z := W.attr "pipesize" self; then! W.call "fcntl.fcntl(_, _, _)" [p.2, (W.glob "fcntl.F_SETPIPE_SZ"), z]; gives p
theorem newPipe_is {h : O → U → Prop} {self : O} {err : O} {s : U} {k : (O × O) → U → Prop} : Tries (newPipe W self err s) k h ↔ NewPipeIs W h self err s k := by
  part_p newPipe NewPipeIs []
/-- DEVNULL is `_get_devnull()`, an int is itself, and of anything else `fileno()` is asked. -/
def GivenIs (h : O → U → Prop) (self : O) (x : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [x, (W.int (-3))]; if b = true then
    Go h (W.call "_._get_devnull()" [self]) s k
  else
  after b := W.test "isinstance(_, int)" [x]; if b = true then
    gives x
  else
  Go h (W.call "_.fileno()" [x]) s k
theorem given_is {h : O → U → Prop} {self : O} {x : O} {s : U} {k : O → U → Prop} : Tries (given W self x s) k h ↔ GivenIs W h self x s k := by
  part_p given GivenIs []
/-- For `stdin`: -1 and -1 for None; the two ends of a new pipe for PIPE; else what was given, and -1 -/
def InHandlesIs (h : O → U → Prop) (self : O) (err : O) (x : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  if W.isNone x = true then
    gives (W.int (-1), W.int (-1))
  else
  after b := W.test "_ == _" [x, (W.int (-1))]; if b = true then
    NewPipeIs W h self err s k
  else
  GivenIs W h self x s fun f s =>
  gives (f, W.int (-1))
theorem inHandles_is {h : O → U → Prop} {self : O} {err : O} {x : O} {s : U} {k : (O × O) → U → Prop} : Tries (inHandles W self err x s) k h ↔ InHandlesIs W h self err x s k := by
  part_p inHandles InHandlesIs [newPipe_is, given_is]
/-- For `stdout`: -1 and -1 for None; the two ends of a new pipe for PIPE; else -1 and what was given -/
def OutHandlesIs (h : O → U → Prop) (self : O) (err : O) (x : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  if W.isNone x = true then
    gives (W.int (-1), W.int (-1))
  else
  after b := W.test "_ == _" [x, (W.int (-1))]; if b = true then
    NewPipeIs W h self err s k
  else
  GivenIs W h self x s fun f s =>
  gives (W.int (-1), f)
theorem outHandles_is {h : O → U → Prop} {self : O} {err : O} {x : O} {s : U} {k : (O × O) → U → Prop} : Tries (outHandles W self err x s) k h ↔ OutHandlesIs W h self err x s k := by
  part_p outHandles OutHandlesIs [newPipe_is, given_is]
/-- For `stderr`: as for `stdout`, and STDOUT is the child's end of `stdout`, or `sys.__stdout__.fileno()` if that is -1. -/
def ErrHandlesIs (h : O → U → Prop) (self : O) (err : O) (x : O) (c2pwrite : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  if W.isNone x = true then
    gives (W.int (-1), W.int (-1))
  else
  after b := W.test "_ == _" [x, (W.int (-1))]; if b = true then
    NewPipeIs W h self err s k
  else
  after b := W.test "_ == _" [x, (W.int (-2))]; if b = true then
    after b := W.test "_ != _" [c2pwrite, (W.int (-1))]; if b = true then
      gives (W.int (-1), c2pwrite)
    else
    after f := W.call "sys.__stdout__.fileno()" []; gives (W.int (-1), f)
  else
  GivenIs W h self x s fun f s =>
  gives (W.int (-1), f)
theorem errHandles_is {h : O → U → Prop} {self : O} {err : O} {x : O} {c2pwrite : O} {s : U} {k : (O × O) → U → Prop} : Tries (errHandles W self err x c2pwrite s) k h ↔ ErrHandlesIs W h self err x c2pwrite s k := by
  part_p errHandles ErrHandlesIs [newPipe_is, given_is]
/-- Six descriptors: the child's end and the own end for `stdin`, the own end and the child's end for `stdout`, and the same for `stderr`. An end is -1 if the argument is None; for PIPE both are the ends of a new pipe, of the size `pipesize` if that is over 0; for DEVNULL, an int or a file the child's end is `_get_devnull()`, the int or its `fileno()`, and the own end is -1. STDOUT for `stderr` is the child's end of `stdout`, or that of `sys.__stdout__` without one. All of it is done in the block of `_on_error_fd_closer()`, which gets each end of a new pipe. -/
def GetHandlesIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let stdin := a.2.1; let stdout := a.2.2.1; let stderr := a.2.2.2
  after c := W.call "_._on_error_fd_closer()" [self]; WithE W h c s (fun r s =>
  gives (W.tup [r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2])) fun err s k h =>
    InHandlesIs W h self err stdin s fun a1 s =>
    OutHandlesIs W h self err stdout s fun a2 s =>
    ErrHandlesIs W h self err stderr a2.2 s fun a3 s =>
    gives (a1, a2, a3)
theorem getHandles_only : Only (fun a s R => GetHandlesIs W a s (Ret R) (Err R)) (getHandles W) := by same_p getHandles GetHandlesIs [inHandles_is, outHandles_is, errHandles_is]
/-- If `restore_signals` is true: of SIGPIPE, SIGXFZ and SIGXFSZ those that `signal` has are the list `setsigdef`. -/
def SignalSetIs (h : O → U → Prop) (restore : O) (kwargs : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.truth restore; if b = false then
    gives ()
  else
  Each (fun l x s k =>
    after v := W.call "getattr(_, _, _)" [(W.glob "signal"), (W.s x), W.none]; if W.isNone v = true then
      gives l
    else
    gives (l ++ [v])) ["SIGPIPE", "SIGXFZ", "SIGXFSZ"] [] s fun l s =>
  then! W.call "_[_] = _" [kwargs, (W.s "setsigdef"), (W.lst l)]; gives ()
theorem signalSet_is {h : O → U → Prop} {restore : O} {kwargs : O} {s : U} {k : Unit → U → Prop} : Tries (signalSet W restore kwargs s) k h ↔ SignalSetIs W h restore kwargs s k := by
  part_p signalSet SignalSetIs []
/-- The own ends that are not -1 are closed; the child's ends that are not -1 become 0, 1 and 2; and if `close_fds` is true, everything from 3 on is closed. -/
def FileActionsIs (h : O → U → Prop) (p2cread : O) (p2cwrite : O) (c2pread : O) (c2pwrite : O) (errread : O) (errwrite : O) (closeFds : O) (s : U) (k : (List O) → U → Prop) : Prop :=
  Each (fun l f s k =>
    after b := W.test "_ != _" [f, (W.int (-1))]; if b = false then
      gives l
    else
    gives (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSE", f]])) [p2cwrite, c2pread, errread] [] s fun l s =>
  Each (fun l f s k =>
    after b := W.test "_ != _" [f.1, (W.int (-1))]; if b = false then
      gives l
    else
    gives (l ++ [W.tup [W.glob "os.POSIX_SPAWN_DUP2", f.1, W.int f.2]])) [(p2cread, (0 : Int)), (c2pwrite, 1), (errwrite, 2)] l s fun l s =>
  after b := W.truth closeFds; if b = false then
    gives l
  else
  gives (l ++ [W.tup [W.glob "os.POSIX_SPAWN_CLOSEFROM", W.int 3]])
theorem fileActions_is {h : O → U → Prop} {p2cread : O} {p2cwrite : O} {c2pread : O} {c2pwrite : O} {errread : O} {errwrite : O} {closeFds : O} {s : U} {k : (List O) → U → Prop} : Tries (fileActions W p2cread p2cwrite c2pread c2pwrite errread errwrite closeFds s) k h ↔ FileActionsIs W h p2cread p2cwrite c2pread c2pwrite errread errwrite closeFds s k := by
  part_p fileActions FileActionsIs []
/-- The keywords for `os.posix_spawn`: `setsigdef`, if `restore_signals` is true, with those of SIGPIPE, SIGXFZ and SIGXFSZ that `signal` has; and `file_actions`, if there is one: the own ends that are not -1 are closed, the child's ends that are not -1 become 0, 1 and 2, and with `close_fds` all from 3 on are closed. What the call gives is `pid`; `_child_created` becomes True, and then `_close_pipe_fds` closes the child's ends. -/
def PosixSpawnIs (a : O × O × O × O × O × O × O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let args := a.2.1; let executable := a.2.2.1; let env := a.2.2.2.1; let restore := a.2.2.2.2.1; let closeFds := a.2.2.2.2.2.1; let p2cread := a.2.2.2.2.2.2.1; let p2cwrite := a.2.2.2.2.2.2.2.1; let c2pread := a.2.2.2.2.2.2.2.2.1; let c2pwrite := a.2.2.2.2.2.2.2.2.2.1; let errread := a.2.2.2.2.2.2.2.2.2.2.1; let errwrite := a.2.2.2.2.2.2.2.2.2.2.2
  after d := W.call "{}" []; SignalSetIs W h restore d s fun _ s =>
  FileActionsIs W h p2cread p2cwrite c2pread c2pwrite errread errwrite closeFds s fun l s =>
  let k := fun u (s : U) => (
    after p := W.call "os.posix_spawn(_, _, _, **_)" [executable, args, env, d]; put "pid" self p; put "_child_created" self (W.bool true);
    then! W.call "_._close_pipe_fds(_, _, _, _, _, _)" [self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]; gives () : Prop)
  if l = [] then
    gives ()
  else
  then! W.call "_[_] = _" [d, (W.s "file_actions"), (W.lst l)]; gives ()
theorem posixSpawn_only : Only (fun a s R => PosixSpawnIs W a s (Ret R) (Err R)) (posixSpawn W) := by same_p posixSpawn PosixSpawnIs [signalSet_is, fileActions_is]
/-- `returncode` becomes minus `WSTOPSIG` of the status if `WIFSTOPPED` of it is true, else `waitstatus_to_exitcode` of it. -/
def HandleExitIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let sts := a.2.1; let safe := a.2.2.getD (W.glob "_del_safe")
  after w := W.call "_.WIFSTOPPED(_)" [safe, sts]; after b := W.truth w; if b = true then
    after g := W.call "_.WSTOPSIG(_)" [safe, sts]; after g := W.call "-_" [g]; put "returncode" self g; gives ()
  else
  after g := W.call "_.waitstatus_to_exitcode(_)" [safe, sts]; put "returncode" self g; gives ()
theorem handleExit_only : Only (fun a s R => HandleExitIs W a s (Ret R) (Err R)) (handleExit W) := by same_p handleExit HandleExitIs []
/-- If `returncode` is not None now, it is the result at once. Else `waitpid` for the pid with WNOHANG; if the pid that it gives is equal to `pid`, `_handle_exitstatus` gets the status. After an OSError of this `returncode` becomes `_deadstate` if that is not None, else 0 if the `errno` is equal to ECHILD. -/
def AskChildIs (h : O → U → Prop) (self : O) (dead : O) (safe : O) (s : U) (k : (Option O) → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      if W.isNone dead = false then
        put "returncode" self dead; gives none
      else
      after x := W.attr "errno" e; after y := W.attr "ECHILD" safe; after b := W.test "_ == _" [x, y]; if b = true then
        put "returncode" self (W.int 0); gives none
      else
      gives none
    else h e s : Prop)
  after r := W.attr "returncode" self; if W.isNone r = false then
    after r := W.attr "returncode" self; gives (some r)
  else
  after p := W.attr "pid" self; after w := W.attr "WNOHANG" safe; after p := W.call "_.waitpid(_, _)" [safe, p, w]; after p := W.pair p; after q := W.attr "pid" self;
  after b := W.test "_ == _" [p.1, q]; if b = true then
    then! W.call "_._handle_exitstatus(_)" [self, p.2]; gives none
  else
  gives none
theorem askChild_is {h : O → U → Prop} {self : O} {dead : O} {safe : O} {s : U} {k : (Option O) → U → Prop} : Tries (askChild W self dead safe s) k h ↔ AskChildIs W h self dead safe s k := by
  part_p askChild AskChildIs []
/-- `returncode` if it is not None. Else the lock is asked for without waiting; if another has it, None. Under the lock: `returncode`, if another thread has set it now; else `waitpid` for the pid with WNOHANG, and if it gives this pid, `_handle_exitstatus` with the status. After an OSError `returncode` becomes `_deadstate` if that is not None, else 0 if `errno` is ECHILD; other errors are ignored. The lock is given back in each case. The result is `returncode`, read again. -/
def InternalPollIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let dead := a.2.1.getD W.none; let safe := a.2.2.getD (W.glob "_del_safe")
  after r := W.attr "returncode" self; if W.isNone r = false then
    Go h (W.attr "returncode" self) s k
  else
  after l := W.attr "_waitpid_lock" self; after g := W.call "_.acquire(_)" [l, (W.bool false)]; after b := W.truth g; if b = false then
    gives W.none
  else
  let k := fun x (s : U) => (
    if x.isSome = true then
      gives (x.getD W.none)
    else
    Go h (W.attr "returncode" self) s k : Prop)
  let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    after l := W.attr "_waitpid_lock" self; then! W.call "_.release()" [l]; gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    after l := W.attr "_waitpid_lock" self; then! W.call "_.release()" [l]; gives () : Prop)
  AskChildIs W h self dead safe s k
theorem internalPoll_only : Only (fun a s R => InternalPollIs W a s (Ret R) (Err R)) (internalPoll W) := by same_p internalPoll InternalPollIs [askChild_is]
/-- `os.waitpid` of the pid with the flags, unpacked into two; a ChildProcessError gives the pid of the process and 0. The result is the pair. -/
def TryWaitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let flags := a.2
  let k := fun r (s : U) => (
    gives (W.tup [r.1, r.2]) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "ChildProcessError" e = true then
      after p := W.attr "pid" self; gives (p, (W.int 0))
    else h e s : Prop)
  after p := W.attr "pid" self; after p := W.call "os.waitpid(_, _)" [p, flags]; Go h (W.pair p) s k
theorem tryWait_only : Only (fun a s R => TryWaitIs W a s (Ret R) (Err R)) (tryWait W) := by same_p tryWait TryWaitIs []
/-- Is what `_deadline_remaining` gives at most 0? -/
def TimeUpIs (h : O → U → Prop) (endtime : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after d := W.call "_deadline_remaining(_)" [endtime]; Go h (W.test "_ <= _" [d, (W.int 0)]) s k
theorem timeUp_is {h : O → U → Prop} {endtime : O} {s : U} {k : Bool → U → Prop} : Tries (timeUp W endtime s) k h ↔ TimeUpIs W h endtime s k := by
  part_p timeUp TimeUpIs []
/-- A TimeoutExpired with `args` and the timeout -/
def ExpiredIs (h : O → U → Prop) (self : O) (timeout : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after c := W.attr "args" self; h (W.exc "TimeoutExpired" [c, timeout]) s
theorem expired_is {h : O → U → Prop} {self : O} {timeout : O} {s : U} {k : Bool → U → Prop} : Tries (expired W self timeout s) k h ↔ ExpiredIs W h self timeout s k := by
  part_p expired ExpiredIs []
/-- The smaller of what remains and `_MAXIMUM_WAIT_TIMEOUT`, but not under 0 -/
def SliceIs (h : O → U → Prop) (endtime : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.call "_deadline_remaining(_)" [endtime]; after d := W.call "min(_, _)" [d, (W.glob "_MAXIMUM_WAIT_TIMEOUT")]; Go h (W.call "max(_, _)" [d, (W.int 0)]) s k
theorem slice_is {h : O → U → Prop} {endtime : O} {s : U} {k : O → U → Prop} : Tries (slice W endtime s) k h ↔ SliceIs W h endtime s k := by
  part_p slice SliceIs []
/-- A `select.poll()` is asked for the descriptor until it has an event, in slices of at most `_MAXIMUM_WAIT_TIMEOUT`, each times 1000; if there is none and nothing remains, a TimeoutExpired. -/
def PollPidIs (n : Nat) (h : O → U → Prop) (self : O) (timeout : O) (fd : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after q := W.call "select.poll()" []; then! W.call "_.register(_, _)" [q, fd, (W.glob "select.POLLIN")]; after t := W.call "_time()" []; after endtime := W.call "_ + _" [t, timeout];
  While W h (fun u s k =>
    SliceIs W h endtime s fun d s =>
    after d := W.call "_ * _" [d, (W.int 1000)]; after v := W.call "_.poll(_)" [q, d]; after b := W.truth v; if b = true then
      gives (.inr true)
    else
    TimeUpIs W h endtime s fun b s =>
    if b = true then
      ExpiredIs W h self timeout s fun x s =>
      gives (.inr x)
    else
    gives (.inl ())) n () s fun r s =>
  gives r
theorem pollPid_is {n : Nat} {h : O → U → Prop} {self : O} {timeout : O} {fd : O} {s : U} {k : Bool → U → Prop} : Tries (pollPid W n self timeout fd s) k h ↔ PollPidIs W n h self timeout fd s k := by
  part_p pollPid PollPidIs [slice_is, timeUp_is, expired_is]
/-- False if `_CAN_USE_PIDFD_OPEN` is false or `os.pidfd_open` of the pid raises an OSError. Else True as soon as `poll` reports the descriptor, and a TimeoutExpired with `args` and the timeout when nothing remains and it does not. One wait is not longer than `_MAXIMUM_WAIT_TIMEOUT`. The descriptor is closed in each case. -/
def WaitPidfdIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2
  after v := W.call "_CAN_USE_PIDFD_OPEN" []; after b := W.truth v; if b = false then
    gives (W.bool false)
  else
  let k := fun f (s : U) => (
    if f.isNone = true then
      gives (W.bool false)
    else
    let k0 := k
    let h0 := h
    let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
      then! W.call "os.close(_)" [(f.getD W.none)]; gives () : Prop)
    let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
      then! W.call "os.close(_)" [(f.getD W.none)]; gives () : Prop)
    PollPidIs W n h self timeout (f.getD W.none) s fun b s =>
    gives (W.bool b) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives none
    else h e s : Prop)
  after p := W.attr "pid" self; after f := W.call "os.pidfd_open(_, _)" [p, (W.int 0)]; gives (some f)
theorem waitPidfd_only (n : Nat) : Only (fun a s R => WaitPidfdIs W n a s (Ret R) (Err R)) (waitPidfd W n) := by same_p waitPidfd WaitPidfdIs [pollPid_is]
/-- `control` with the list, 1 and the time, but not under 0; none after an OSError -/
def AskQueueIs (h : O → U → Prop) (kq : O) (l : O) (d : O) (s : U) (k : (Option O) → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives none
    else h e s : Prop)
  after m := W.call "max(_, _)" [d, (W.int 0)]; after v := W.call "_.control(_, _, _)" [kq, l, (W.int 1), m]; gives (some v)
theorem askQueue_is {h : O → U → Prop} {kq : O} {l : O} {d : O} {s : U} {k : (Option O) → U → Prop} : Tries (askQueue W kq l d s) k h ↔ AskQueueIs W h kq l d s k := by
  part_p askQueue AskQueueIs []
/-- An event for the end of the process is given to the queue with the first `control`, and none later. `control` is called until it gives an event, in slices; False after an OSError of it; if there is none and nothing remains, a TimeoutExpired. -/
def QueuePidIs (n : Nat) (h : O → U → Prop) (self : O) (timeout : O) (kq : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after p := W.attr "pid" self; after f := W.call "_ | _" [(W.glob "select.KQ_EV_ADD"), (W.glob "select.KQ_EV_ONESHOT")];
  after v := W.call "select.kevent(_, filter=_, flags=_, fflags=_)" [p, (W.glob "select.KQ_FILTER_PROC"), f, (W.glob "select.KQ_NOTE_EXIT")]; after t := W.call "_time()" [];
  after endtime := W.call "_ + _" [t, timeout]; While W h (fun l s k =>
    after d := W.call "_deadline_remaining(_)" [endtime]; after d := W.call "min(_, _)" [d, (W.glob "_MAXIMUM_WAIT_TIMEOUT")]; AskQueueIs W h kq l d s fun v s =>
    if v.isNone = true then
      gives (.inr false)
    else
    after b := W.truth (v.getD W.none); if b = true then
      gives (.inr true)
    else
    TimeUpIs W h endtime s fun b s =>
    if b = true then
      ExpiredIs W h self timeout s fun x s =>
      gives (.inr x)
    else
    gives (.inl W.none)) n (W.lst [v]) s fun r s =>
  gives r
theorem queuePid_is {n : Nat} {h : O → U → Prop} {self : O} {timeout : O} {kq : O} {s : U} {k : Bool → U → Prop} : Tries (queuePid W n self timeout kq s) k h ↔ QueuePidIs W n h self timeout kq s k := by
  part_p queuePid QueuePidIs [askQueue_is, timeUp_is, expired_is]
/-- False if `_CAN_USE_KQUEUE` is false or `select.kqueue()` raises an OSError. An event for the end of the process is added with the first `control`; a later one gets None. True as soon as `control` gives an event, False after an OSError of it, and a TimeoutExpired with `args` and the timeout when nothing remains. One wait is not longer than `_MAXIMUM_WAIT_TIMEOUT` and not under 0. The queue is closed in each case. -/
def WaitKqueueIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2
  after v := W.call "_CAN_USE_KQUEUE" []; after b := W.truth v; if b = false then
    gives (W.bool false)
  else
  let k := fun f (s : U) => (
    if f.isNone = true then
      gives (W.bool false)
    else
    let k0 := k
    let h0 := h
    let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
      then! W.call "_.close()" [(f.getD W.none)]; gives () : Prop)
    let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
      then! W.call "_.close()" [(f.getD W.none)]; gives () : Prop)
    QueuePidIs W n h self timeout (f.getD W.none) s fun b s =>
    gives (W.bool b) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives none
    else h e s : Prop)
  after f := W.call "select.kqueue()" []; gives (some f)
theorem waitKqueue_only (n : Nat) : Only (fun a s R => WaitKqueueIs W n a s (Ret R) (Err R)) (waitKqueue W n) := by same_p waitKqueue WaitKqueueIs [queuePid_is]
/-- `_try_wait`, whose value is unpacked into two. Where the source has the `assert`, a pid that is neither that of the process nor 0 is an AssertionError. If it is that of the process, `_handle_exitstatus` gets the status. Was it? -/
def ReapIs (h : O → U → Prop) (self : O) (flags : O) (check : Bool) (s : U) (k : Bool → U → Prop) : Prop :=
  after r := W.call "_._try_wait(_)" [self, flags]; after r := W.pair r; if check = true then
    after p := W.attr "pid" self; after b := W.test "_ == _" [r.1, p]; let k := fun ok (s : U) => (
      if ok = false then
        h (W.exc "AssertionError" []) s
      else
      after p := W.attr "pid" self; after b := W.test "_ == _" [r.1, p]; if b = false then
        gives false
      else
      then! W.call "_._handle_exitstatus(_)" [self, r.2]; gives true : Prop)
    if b = true then
      gives true
    else
    Go h (W.test "_ == _" [r.1, (W.int 0)]) s k
  else
  after p := W.attr "pid" self; after b := W.test "_ == _" [r.1, p]; if b = false then
    gives false
  else
  then! W.call "_._handle_exitstatus(_)" [self, r.2]; gives true
theorem reap_is {h : O → U → Prop} {self : O} {flags : O} {check : Bool} {s : U} {k : Bool → U → Prop} : Tries (reap W self flags check s) k h ↔ ReapIs W h self flags check s k := by
  part_p reap ReapIs []
/-- Does `_wait_pidfd`, or else `_wait_kqueue`, say that the process is gone? -/
def GoneIs (h : O → U → Prop) (self : O) (timeout : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after v := W.call "_._wait_pidfd(_)" [self, timeout]; after b := W.truth v; if b = true then
    gives true
  else
  after v := W.call "_._wait_kqueue(_)" [self, timeout]; Go h (W.truth v) s k
theorem gone_is {h : O → U → Prop} {self : O} {timeout : O} {s : U} {k : Bool → U → Prop} : Tries (gone W self timeout s) k h ↔ GoneIs W h self timeout s k := by
  part_p gone GoneIs []
/-- Under the lock: `returncode` if another thread has set it, or if the child is reaped now. With them True. Else the end time minus the time that has passed since the start, and False -/
def AfterGoneIs (h : O → U → Prop) (self : O) (started : O) (endtime : O) (s : U) (k : (O × Bool) → U → Prop) : Prop :=
  after l := W.attr "_waitpid_lock" self; WithE W h l s (fun r s =>
  gives r) fun _x s k h =>
    after r := W.attr "returncode" self; if W.isNone r = false then
      after r := W.attr "returncode" self; gives (r, true)
    else
    ReapIs W h self (W.glob "os.WNOHANG") true s fun b s =>
    if b = true then
      after r := W.attr "returncode" self; gives (r, true)
    else
    after t := W.call "_time()" []; after d := W.call "_ - _" [t, started]; after d := W.call "_ -= _" [endtime, d]; gives (d, false)
theorem afterGone_is {h : O → U → Prop} {self : O} {started : O} {endtime : O} {s : U} {k : (O × Bool) → U → Prop} : Tries (afterGone W self started endtime s) k h ↔ AfterGoneIs W h self started endtime s k := by
  part_p afterGone AfterGoneIs [reap_is]
/-- If the lock can be had at once: is `returncode` set by another thread, or the child reaped now? The lock is given back in each case. -/
def LockedTryIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after l := W.attr "_waitpid_lock" self; after g := W.call "_.acquire(_)" [l, (W.bool false)]; after b := W.truth g; if b = false then
    gives false
  else
  let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    after l := W.attr "_waitpid_lock" self; then! W.call "_.release()" [l]; gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    after l := W.attr "_waitpid_lock" self; then! W.call "_.release()" [l]; gives () : Prop)
  after r := W.attr "returncode" self; if W.isNone r = false then
    gives true
  else
  ReapIs W h self (W.glob "os.WNOHANG") true s k
theorem lockedTry_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (lockedTry W self s) k h ↔ LockedTryIs W h self s k := by
  part_p lockedTry LockedTryIs [reap_is]
/-- Until the child is reaped: when what remains is at most 0, a TimeoutExpired with `args` and the timeout; else a sleep of twice the time of the last one, from 0.0005 on, but not more than what remains and not more than 0.05 -/
def BusyIs (n : Nat) (h : O → U → Prop) (self : O) (timeout : O) (endtime : O) (s : U) (k : Unit → U → Prop) : Prop :=
  While W h (fun d s k =>
    LockedTryIs W h self s fun b s =>
    if b = true then
      gives (.inr ())
    else
    after r := W.call "_deadline_remaining(_)" [endtime]; after b := W.test "_ <= _" [r, (W.int 0)]; if b = true then
      ExpiredIs W h self timeout s fun x s =>
      gives (.inr ())
    else
    after d := W.call "_ * _" [d, (W.int 2)]; after d := W.call "min(_, _, _)" [d, r, (W.glob "0.05")]; then! W.call "time.sleep(_)" [d]; gives (.inl d)) n (W.glob "0.0005") s fun u s =>
  gives ()
theorem busy_is {n : Nat} {h : O → U → Prop} {self : O} {timeout : O} {endtime : O} {s : U} {k : Unit → U → Prop} : Tries (busy W n self timeout endtime s) k h ↔ BusyIs W n h self timeout endtime s k := by
  part_p busy BusyIs [lockedTry_is, expired_is]
/-- As long as `returncode` is None: under the lock, if it is still None, `_try_wait(0)`, and if that gives the pid of the process, `_handle_exitstatus` -/
def ForeverIs (n : Nat) (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  While W h (fun u s k =>
    after r := W.attr "returncode" self; if W.isNone r = false then
      gives (.inr ())
    else
    after l := W.attr "_waitpid_lock" self; WithE W h l s (fun b s =>
    if b = true then
      gives (.inr ())
    else
    gives (.inl ())) fun _x s k h =>
      after r := W.attr "returncode" self; if W.isNone r = false then
        gives true
      else
      ReapIs W h self (W.int 0) false s fun b s =>
      gives false) n () s fun u s =>
  gives ()
theorem forever_is {n : Nat} {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (forever W n self s) k h ↔ ForeverIs W n h self s k := by
  part_p forever ForeverIs [reap_is]
/-- `returncode` if it is not None. Without a timeout, `_try_wait(0)` under the lock until `returncode` is set. With one: a TimeoutExpired if it is under 0; the clock; if `_wait_pidfd` or else `_wait_kqueue` is true, then under the lock `returncode`, if it is set now, or one `_try_wait(WNOHANG)`; if the child is still not reaped, the time that has passed is taken off the end time, which the clock has not needed: the end is then earlier by it. Then the busy loop: the lock is asked for without waiting; under it `returncode` is looked at and the child reaped with WNOHANG; if that is not done, a TimeoutExpired with `args` and the timeout when at most 0 remains, else a sleep. A pid that is neither that of the process nor 0 is an AssertionError where the source asserts. The result is `returncode`, read again. -/
def WaitInnerIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2
  after r := W.attr "returncode" self; if W.isNone r = false then
    Go h (W.attr "returncode" self) s k
  else
  if W.isNone timeout = true then
    ForeverIs W n h self s fun _ s =>
    Go h (W.attr "returncode" self) s k
  else
  after b := W.test "_ < _" [timeout, (W.int 0)]; if b = true then
    ExpiredIs W h self timeout s fun x s =>
    gives W.none
  else
  after t := W.call "_time()" []; after e2 := W.call "_ + _" [t, timeout]; GoneIs W h self timeout s fun b s =>
  let k := fun x (s : U) => (
    if x.2 = true then
      gives x.1
    else
    BusyIs W n h self timeout x.1 s fun _ s =>
    Go h (W.attr "returncode" self) s k : Prop)
  if b = false then
    gives (e2, false)
  else
  AfterGoneIs W h self t e2 s k
theorem waitInner_only (n : Nat) : Only (fun a s R => WaitInnerIs W n a s (Ret R) (Err R)) (waitInner W n) := by same_p waitInner WaitInnerIs [forever_is, expired_is, gone_is, afterGone_is, busy_is]
/-- `stdin` is closed; a BrokenPipeError is ignored. -/
def CloseQuiet2Is (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "BrokenPipeError" e = true then
      gives ()
    else h e s : Prop)
  after f := W.attr "stdin" self; then! W.call "_.close()" [f]; gives ()
theorem closeQuiet2_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (closeQuiet2 W self s) k h ↔ CloseQuiet2Is W h self s k := by
  part_p closeQuiet2 CloseQuiet2Is []
/-- If `stdin` is true and the communication has not started, `_flush_stdin` of it, and if the input is false it is closed, where a BrokenPipeError is ignored. -/
def BeginIs (h : O → U → Prop) (self : O) (input : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after f := W.attr "stdin" self; after b := W.truth f; if b = false then
    gives ()
  else
  after c := W.attr "_communication_started" self; after b := W.truth c; if b = true then
    gives ()
  else
  after f := W.attr "stdin" self; then! W.call "_flush_stdin(_)" [f]; after b := W.truth input; if b = true then
    gives ()
  else
  CloseQuiet2Is W h self s fun _ s =>
  gives ()
theorem begin_is {h : O → U → Prop} {self : O} {input : O} {s : U} {k : Unit → U → Prop} : Tries (begin W self input s) k h ↔ BeginIs W h self input s k := by
  part_p begin BeginIs [closeQuiet2_is]
/-- If the attribute is true, a new list is stored for it in `_fileobj2output`. -/
def NewBufferIs (h : O → U → Prop) (self : O) (name : String) (s : U) (k : Unit → U → Prop) : Prop :=
  after f := W.attr name self; after b := W.truth f; if b = false then
    gives ()
  else
  after l := W.call "[]" []; after d := W.attr "_fileobj2output" self; after f := W.attr name self; then! W.call "_[_] = _" [d, f, l]; gives ()
theorem newBuffer_is {h : O → U → Prop} {self : O} {name : String} {s : U} {k : Unit → U → Prop} : Tries (newBuffer W self name s) k h ↔ NewBufferIs W h self name s k := by
  part_p newBuffer NewBufferIs []
/-- If the communication has not started, `_fileobj2output` becomes a new dict with a new list for `stdout` and for `stderr`, each if it is true. -/
def BuffersIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after c := W.attr "_communication_started" self; after b := W.truth c; if b = true then
    gives ()
  else
  after d := W.call "{}" []; put "_fileobj2output" self d; NewBufferIs W h self ("stdout") s fun _ s =>
  NewBufferIs W h self ("stderr") s fun _ s =>
  gives ()
theorem buffers_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (buffers W self s) k h ↔ BuffersIs W h self s k := by
  part_p buffers BuffersIs [newBuffer_is]
/-- Its list, or None if the attribute is false -/
def BufferOfIs (h : O → U → Prop) (self : O) (name : String) (s : U) (k : O → U → Prop) : Prop :=
  after f := W.attr name self; after b := W.truth f; if b = false then
    gives W.none
  else
  after d := W.attr "_fileobj2output" self; after f := W.attr name self; Go h (W.call "_[_]" [d, f]) s k
theorem bufferOf_is {h : O → U → Prop} {self : O} {name : String} {s : U} {k : O → U → Prop} : Tries (bufferOf W self name s) k h ↔ BufferOfIs W h self name s k := by
  part_p bufferOf BufferOfIs []
/-- Is the attribute true and not closed? -/
def Open_Is (h : O → U → Prop) (self : O) (name : String) (s : U) (k : Bool → U → Prop) : Prop :=
  after f := W.attr name self; after b := W.truth f; if b = false then
    gives false
  else
  after f := W.attr name self; after c := W.attr "closed" f; after b := W.truth c; gives (!b)
theorem open__is {h : O → U → Prop} {self : O} {name : String} {s : U} {k : Bool → U → Prop} : Tries (open_ W self name s) k h ↔ Open_Is W h self name s k := by
  part_p open_ Open_Is []
/-- An output that is true and not closed is registered for reading. -/
def RegisterIs (h : O → U → Prop) (self : O) (q : O) (name : String) (s : U) (k : Unit → U → Prop) : Prop :=
  Open_Is W h self name s fun b s =>
  if b = false then
    gives ()
  else
  after f := W.attr name self; then! W.call "_.register(_, _)" [q, f, (W.glob "selectors.EVENT_READ")]; gives ()
theorem register_is {h : O → U → Prop} {self : O} {q : O} {name : String} {s : U} {k : Unit → U → Prop} : Tries (register W self q name s) k h ↔ RegisterIs W h self q name s k := by
  part_p register RegisterIs [open__is]
/-- `stdin` if it is true, `_input` is, and it is not closed; else None -/
def WritableIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  after f := W.attr "stdin" self; after b := W.truth f; if b = false then
    gives W.none
  else
  after i := W.attr "_input" self; after b := W.truth i; if b = false then
    gives W.none
  else
  after f := W.attr "stdin" self; after c := W.attr "closed" f; after b := W.truth c; if b = true then
    gives W.none
  else
  Go h (W.attr "stdin" self) s k
theorem writable_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (writable W self s) k h ↔ WritableIs W h self s k := by
  part_p writable WritableIs []
/-- `stdin` is registered for writing if it is true, not closed, and there is input; the two outputs for reading. `_communicate_io_posix` gets all this, with `close_on_eof=True`; it gives the new offset, which is kept if there is input, and whether all is done. -/
def ExchangeIs (h : O → U → Prop) (self : O) (q : O) (view : O) (off : O) (endtime : O) (s : U) (k : O → U → Prop) : Prop :=
  Open_Is W h self ("stdin") s fun b s =>
  let k := fun i (s : U) => (
    RegisterIs W h self q ("stdout") s fun _ s =>
    RegisterIs W h self q ("stderr") s fun _ s =>
    WritableIs W h self s fun f s =>
    after d := W.attr "_fileobj2output" self; after r := W.call "_communicate_io_posix(_, _, _, _, _, _, close_on_eof=_)" [q, f, view, off, d, endtime, (W.bool true)]; after r := W.pair r;
    after i := W.attr "_input" self; after b := W.truth i; if b = false then
      gives r.2
    else
    put "_input_offset" self r.1; gives r.2 : Prop)
  if b = false then
    gives ()
  else
  after i := W.attr "_input" self; after b := W.truth i; if b = false then
    gives ()
  else
  after f := W.attr "stdin" self; then! W.call "_.register(_, _)" [q, f, (W.glob "selectors.EVENT_WRITE")]; gives ()
theorem exchange_is {h : O → U → Prop} {self : O} {q : O} {view : O} {off : O} {endtime : O} {s : U} {k : O → U → Prop} : Tries (exchange W self q view off endtime s) k h ↔ ExchangeIs W h self q view off endtime s k := by
  part_p exchange ExchangeIs [open__is, register_is, writable_is]
/-- The pieces joined, None for None -/
def JoinAllIs (h : O → U → Prop) (l : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone l = true then
    gives W.none
  else
  Go h (W.call "_.join(_)" [(W.glob "b''"), l]) s k
theorem joinAll_is {h : O → U → Prop} {l : O} {s : U} {k : O → U → Prop} : Tries (joinAll W l s) k h ↔ JoinAllIs W h l s k := by
  part_p joinAll JoinAllIs []
/-- None for None, else `_translate_newlines` with the `encoding` and the `errors` of the file -/
def ToTextIs (h : O → U → Prop) (self : O) (x : O) (name : String) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone x = true then
    gives W.none
  else
  after f := W.attr name self; after e := W.attr "encoding" f; after f := W.attr name self; after r := W.attr "errors" f; Go h (W.call "_._translate_newlines(_, _, _)" [self, x, e, r]) s k
theorem toText_is {h : O → U → Prop} {self : O} {x : O} {name : String} {s : U} {k : O → U → Prop} : Tries (toText W self x name s) k h ↔ ToTextIs W h self x name s k := by
  part_p toText ToTextIs []
/-- `wait` for what remains; a TimeoutExpired of it gets the timeout that was asked for. The pieces that were read are not put into it. -/
def WaitRestIs (h : O → U → Prop) (self : O) (endtime : O) (timeout : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "TimeoutExpired" e = true then
      put "timeout" e timeout; h e s
    else h e s : Prop)
  after d := W.call "_deadline_remaining(_)" [endtime]; then! W.call "_.wait(timeout=_)" [self, d]; gives ()
theorem waitRest_is {h : O → U → Prop} {self : O} {endtime : O} {timeout : O} {s : U} {k : Unit → U → Prop} : Tries (waitRest W self endtime timeout s) k h ↔ WaitRestIs W h self endtime timeout s k := by
  part_p waitRest WaitRestIs []
/-- At the first call `stdin` is flushed, and closed if there is no input, and `_fileobj2output` becomes a new dict with an empty list for each output that is there; a later call finds the lists of the first. `_save_input` keeps the input. A `_PopenSelector` is entered, the files that are open are registered, and `_communicate_io_posix` does the rest from `_input_offset` on, which is kept for the next call. If it is not done in time, `_check_timeout` with the pieces raises the TimeoutExpired; a RuntimeError if it does not. Then `wait` for what remains; a TimeoutExpired of this gets the timeout that was asked for, but not the pieces. The result is the pair of the joined pieces, None for an output that is not there, which are translated with the encoding and the errors of their files if `text_mode` is true. -/
def PopenTalkIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let input := a.2.1; let endtime := a.2.2.1; let timeout := a.2.2.2
  BeginIs W h self input s fun _ s =>
  BuffersIs W h self s fun _ s =>
  BufferOfIs W h self ("stdout") s fun o s =>
  BufferOfIs W h self ("stderr") s fun x s =>
  then! W.call "_._save_input(_)" [self, input]; after i := W.attr "_input" self; after view := W.call "_make_input_view(_)" [i]; let k := fun off (s : U) => (
    after q := W.call "_PopenSelector()" []; WithE W h q s (fun c s =>
    after b := W.truth c; if b = false then
      then! W.call "_._check_timeout(_, _, _, _, skip_check_and_raise=_)" [self, endtime, timeout, o, x, (W.bool true)];
      raises "RuntimeError" (cs "_check_timeout(..., skip_check_and_raise=True) failed to raise TimeoutExpired.")
    else
    WaitRestIs W h self endtime timeout s fun _ s =>
    JoinAllIs W h o s fun o s =>
    JoinAllIs W h x s fun x s =>
    after t := W.attr "text_mode" self; after b := W.truth t; if b = false then
      gives (W.tup [o, x])
    else
    ToTextIs W h self o ("stdout") s fun o s =>
    ToTextIs W h self x ("stderr") s fun x s =>
    gives (W.tup [o, x])) fun z s k h =>
      ExchangeIs W h self z view off endtime s k : Prop)
  after i := W.attr "_input" self; after b := W.truth i; if b = true then
    Go h (W.attr "_input_offset" self) s k
  else
  gives (W.int 0)
theorem popenTalk_only : Only (fun a s R => PopenTalkIs W a s (Ret R) (Err R)) (popenTalk W) := by same_p popenTalk PopenTalkIs [begin_is, buffers_is, bufferOf_is, exchange_is, waitRest_is, joinAll_is, toText_is]
/-- Only if `stdin` is true and `_input` is None: `_input_offset` becomes 0 and `_input` the input, which, if it is not None and `text_mode` is true, is encoded with the encoding and the errors of `stdin`. -/
def SaveInputIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let input := a.2
  after f := W.attr "stdin" self; after b := W.truth f; if b = false then
    gives ()
  else
  after i := W.attr "_input" self; if W.isNone i = false then
    gives ()
  else
  put "_input_offset" self (W.int 0); put "_input" self input; if W.isNone input = true then
    gives ()
  else
  after t := W.attr "text_mode" self; after b := W.truth t; if b = false then
    gives ()
  else
  after i := W.attr "_input" self; after f := W.attr "stdin" self; after e := W.attr "encoding" f; after f := W.attr "stdin" self; after r := W.attr "errors" f;
  after i := W.call "_.encode(_, _)" [i, e, r]; put "_input" self i; gives ()
theorem saveInput_only : Only (fun a s R => SaveInputIs W a s (Ret R) (Err R)) (saveInput W) := by same_p saveInput SaveInputIs []
/-- `poll()`; if `returncode` is not None after that, nothing. Else `os.kill` of the pid with the signal, where a ProcessLookupError is ignored. -/
def SendSignalIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let sig := a.2
  then! W.call "_.poll()" [self]; after r := W.attr "returncode" self; if W.isNone r = false then
    gives ()
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "ProcessLookupError" e = true then
      gives ()
    else h e s : Prop)
  after p := W.attr "pid" self; then! W.call "os.kill(_, _)" [p, sig]; gives ()
theorem sendSignal_only : Only (fun a s R => SendSignalIs W a s (Ret R) (Err R)) (sendSignal W) := by same_p sendSignal SendSignalIs []
/-- `send_signal(signal.SIGTERM)` -/
def TerminateIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "_.send_signal(_)" [self, (W.glob "signal.SIGTERM")]; gives ()
theorem terminate_only : Only (fun a s R => TerminateIs W a s (Ret R) (Err R)) (terminate W) := by same_p terminate TerminateIs []
/-- `send_signal(signal.SIGKILL)` -/
def KillItIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "_.send_signal(_)" [self, (W.glob "signal.SIGKILL")]; gives ()
theorem killIt_only : Only (fun a s R => KillItIs W a s (Ret R) (Err R)) (killIt W) := by same_p killIt KillItIs []
end
end PyLean.CoreLibs.SubprocMod
