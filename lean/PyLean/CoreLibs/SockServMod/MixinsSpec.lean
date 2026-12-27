import PyLean.CoreLibs.SockServMod.Mixins

/-! What these functions of Lib/socketserver.py return, raise, change and call, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `os.waitpid(-1, 0)`, unpacked into two, and the first is discarded from `active_children`; after a ChildProcessError it is cleared. Did no other OSError end the loop? -/
def ReapOneIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "ChildProcessError" e = true then
      after a := W.attr "active_children" self; then! W.call "_.clear()" [a]; gives true
    else if W.isExc "OSError" e = true then
      gives false
    else h e s : Prop)
  after x := W.call "os.waitpid(_, _)" [(W.int (-1)), (W.int 0)]; after p := W.pair x; after a := W.attr "active_children" self; then! W.call "_.discard(_)" [a, p.1]; gives true
theorem reapOne_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (reapOne W self s) k h ↔ ReapOneIs W h self s k := by
  part_p reapOne ReapOneIs []
/-- As long as `active_children` has at least `max_children` members, one child is waited for, until an OSError that is no ChildProcessError. -/
def ReapManyIs (n : Nat) (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  While W h (fun u s k =>
    after a := W.attr "active_children" self; after l := W.num "len(_)" [a]; after m := W.attr "max_children" self; after b := W.test "_ >= _" [(W.int l), m]; if b = false then
      gives (.inr ())
    else
    ReapOneIs W h self s fun b s =>
    if b = true then
      gives (.inl ())
    else
    gives (.inr ())) n () s fun r s =>
  gives r
theorem reapMany_is {n : Nat} {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (reapMany W n self s) k h ↔ ReapManyIs W n h self s k := by
  part_p reapMany ReapManyIs [reapOne_is]
/-- The number is discarded from `active_children`; if this raises a ChildProcessError it is tried once more, and another OSError is ignored. -/
def DropChildIs (h : O → U → Prop) (self : O) (pid : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "ChildProcessError" e = true then
      after a := W.attr "active_children" self; then! W.call "_.discard(_)" [a, pid]; gives ()
    else if W.isExc "OSError" e = true then
      gives ()
    else h e s : Prop)
  after a := W.attr "active_children" self; then! W.call "_.discard(_)" [a, pid]; gives ()
theorem dropChild_is {h : O → U → Prop} {self : O} {pid : O} {s : U} {k : Unit → U → Prop} : Tries (dropChild W self pid s) k h ↔ DropChildIs W h self pid s k := by
  part_p dropChild DropChildIs []
/-- `os.waitpid(pid, flags)` with 0 if `blocking` is true, else WNOHANG; the first of the two that it gives, which is 0 for a child that runs, is discarded from `active_children`, and after a ChildProcessError the number itself is; another OSError is ignored. -/
def ReapThisIs (h : O → U → Prop) (self : O) (blocking : O) (pid : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let k := fun r (s : U) => (
    if r.1 = false then
      gives ()
    else
    DropChildIs W h self r.2 s k : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "ChildProcessError" e = true then
      after a := W.attr "active_children" self; then! W.call "_.discard(_)" [a, pid]; gives (false, W.none)
    else if W.isExc "OSError" e = true then
      gives (false, W.none)
    else h e s : Prop)
  after b := W.truth blocking; let f := if b = true then W.int 0 else W.glob "os.WNOHANG"
  after x := W.call "os.waitpid(_, _)" [pid, f]; after p := W.pair x; gives (true, p.1)
theorem reapThis_is {h : O → U → Prop} {self : O} {blocking : O} {pid : O} {s : U} {k : Unit → U → Prop} : Tries (reapThis W self blocking pid s) k h ↔ ReapThisIs W h self blocking pid s k := by
  part_p reapThis ReapThisIs [dropChild_is]
/-- Nothing if `active_children` is None. As long as it has at least `max_children` members: `os.waitpid(-1, 0)`, and the first of the two that it gives is discarded; a ChildProcessError clears `active_children`, and any other OSError ends this loop. Then for each number in a copy of `active_children`: `os.waitpid(pid, flags)` with 0 if `blocking` is true, else WNOHANG; the first of the two that it gives, which is 0 for a child that still runs, is discarded, and after a ChildProcessError the number itself is; another OSError is ignored. -/
def CollectChildrenIs (n : Nat) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let blocking := a.2.getD (W.bool false)
  after a := W.attr "active_children" self; if W.isNone a = true then
    gives ()
  else
  ReapManyIs W n h self s fun _ s =>
  after a := W.attr "active_children" self; after l := W.call "_.copy()" [a]; Over W h n l () (fun u pid s k =>
    ReapThisIs W h self blocking pid s k) s fun u s =>
  gives ()
theorem collectChildren_only (n : Nat) : Only (fun a s R => CollectChildrenIs W n a s (Ret R) (Err R)) (collectChildren W n) := by same_p collectChildren CollectChildrenIs [reapMany_is, reapThis_is]
/-- `collect_children()` -/
def ForkTimeoutIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "_.collect_children()" [self]; gives ()
theorem forkTimeout_only : Only (fun a s R => ForkTimeoutIs W a s (Ret R) (Err R)) (forkTimeout W) := by same_p forkTimeout ForkTimeoutIs []
/-- `collect_children()` -/
def ForkActionsIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "_.collect_children()" [self]; gives ()
theorem forkActions_only : Only (fun a s R => ForkActionsIs W a s (Ret R) (Err R)) (forkActions W) := by same_p forkActions ForkActionsIs []
/-- `shutdown_request(request)`, and then in each case `os._exit(status)` -/
def ChildEndIs (h : O → U → Prop) (self : O) (request : O) (status : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    then! W.call "os._exit(_)" [status]; gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    then! W.call "os._exit(_)" [status]; gives () : Prop)
  then! W.call "_.shutdown_request(_)" [self, request]; gives ()
theorem childEnd_is {h : O → U → Prop} {self : O} {request : O} {status : O} {s : U} {k : Unit → U → Prop} : Tries (childEnd W self request status s) k h ↔ ChildEndIs W h self request status s k := by
  part_p childEnd ChildEndIs []
/-- `finish_request`; after an Exception `handle_error`. Then in each case the end, with the status 0 if `finish_request` did not raise, else 1. Another exception, or one of `handle_error`, would go on after that. -/
def ChildRunIs (h : O → U → Prop) (self : O) (request : O) (client : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let k := fun r (s : U) => (
    ChildEndIs W h self request r s k : Prop)
  let h := fun (e : O) (s : U) => (
    ChildEndIs W h self request (W.int 1) s fun _ s =>
    h e s : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "Exception" e = true then
      then! W.call "_.handle_error(_, _)" [self, request, client]; gives (W.int 1)
    else h e s : Prop)
  then! W.call "_.finish_request(_, _)" [self, request, client]; gives (W.int 0)
theorem childRun_is {h : O → U → Prop} {self : O} {request : O} {client : O} {s : U} {k : Unit → U → Prop} : Tries (childRun W self request client s) k h ↔ ChildRunIs W h self request client s k := by
  part_p childRun ChildRunIs [childEnd_is]
/-- `os.fork()`. If the number is true (the parent): if `active_children` is None it becomes a new set; the number is added to it, and `close_request(request)` is called. Else (the child): `finish_request` of the request and the address, after an Exception of it `handle_error`; then, in each case, `shutdown_request(request)`, and then, in each case, `os._exit(status)`, with 0 if `finish_request` did not raise, else 1. If `os._exit` gave back control, an exception that is no Exception would go on. -/
def ForkProcessIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  after pid := W.call "os.fork()" []; after b := W.truth pid; if b = false then
    ChildRunIs W h self request client s k
  else
  after a := W.attr "active_children" self; let k := fun u (s : U) => (
    after a := W.attr "active_children" self; then! W.call "_.add(_)" [a, pid]; then! W.call "_.close_request(_)" [self, request]; gives () : Prop)
  if W.isNone a = false then
    gives ()
  else
  after c := W.call "set()" []; put "active_children" self c; gives ()
theorem forkProcess_only : Only (fun a s R => ForkProcessIs W a s (Ret R) (Err R)) (forkProcess W) := by same_p forkProcess ForkProcessIs [childRun_is]
/-- `server_close` of the next class, and then `collect_children(blocking=block_on_close)` -/
def ForkServerCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "super().server_close()" [self]; after b := W.attr "block_on_close" self; then! W.call "_.collect_children(blocking=_)" [self, b]; gives ()
theorem forkServerClose_only : Only (fun a s R => ForkServerCloseIs W a s (Ret R) (Err R)) (forkServerClose W) := by same_p forkServerClose ForkServerCloseIs []
/-- `reap()`; then, if `daemon` of the thread is false, `append` of the list. -/
def ThreadsAppendIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let thread := a.2
  then! W.call "_.reap()" [self]; after d := W.attr "daemon" thread; after b := W.truth d; if b = true then
    gives ()
  else
  then! W.call "super().append(_)" [self, thread]; gives ()
theorem threadsAppend_only : Only (fun a s R => ThreadsAppendIs W a s (Ret R) (Err R)) (threadsAppend W) := by same_p threadsAppend ThreadsAppendIs []
/-- A copy of the list; the list itself is emptied after it is made. -/
def ThreadsPopAllIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after r := W.call "_[:]" [self]; then! W.call "_[:] = _" [self, (W.lst [])]; gives r
theorem threadsPopAll_only : Only (fun a s R => ThreadsPopAllIs W a s (Ret R) (Err R)) (threadsPopAll W) := by same_p threadsPopAll ThreadsPopAllIs []
/-- `join()` of each thread that `pop_all()` gives, in order; an exception ends it, and the threads that are left are in no list any more. -/
def ThreadsJoinIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after l := W.call "_.pop_all()" [self]; Over W h n l () (fun u t s k =>
    then! W.call "_.join()" [t]; gives ()) s fun u s =>
  gives ()
theorem threadsJoin_only (n : Nat) : Only (fun a s R => ThreadsJoinIs W n a s (Ret R) (Err R)) (threadsJoin W n) := by same_p threadsJoin ThreadsJoinIs []
/-- The list becomes the list of those of its threads, in order, whose `is_alive()` is true; it is changed after all have been asked, so an exception changes nothing. -/
def ThreadsReapIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  Over W h n self ([] : List O) (fun l t s k =>
    after a := W.call "_.is_alive()" [t]; after b := W.truth a; if b = true then
      gives (l ++ [t])
    else
    gives l) s fun l s =>
  then! W.call "_[:] = _" [self, (W.lst l)]; gives ()
theorem threadsReap_only (n : Nat) : Only (fun a s R => ThreadsReapIs W n a s (Ret R) (Err R)) (threadsReap W n) := by same_p threadsReap ThreadsReapIs []
/-- None, whatever the thread is; no step is made. The body is constant. -/
def NoThreadsAppendIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let thread := a.2
  gives W.none
theorem noThreadsAppend_only : Only (fun a s R => NoThreadsAppendIs W a s (Ret R) (Err R)) (noThreadsAppend W) := by same_p noThreadsAppend NoThreadsAppendIs []
/-- None; no step is made. The body is constant. -/
def NoThreadsJoinIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem noThreadsJoin_only : Only (fun a s R => NoThreadsJoinIs W a s (Ret R) (Err R)) (noThreadsJoin W) := by same_p noThreadsJoin NoThreadsJoinIs []
/-- `finish_request` of the request and the address; after an Exception of it `handle_error` of both, and it does not go on. Then, in each case, `shutdown_request(request)`; any other exception, or one of `handle_error`, goes on after that. -/
def ThreadRunIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    then! W.call "_.shutdown_request(_)" [self, request]; gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    then! W.call "_.shutdown_request(_)" [self, request]; gives () : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "Exception" e = true then
      then! W.call "_.handle_error(_, _)" [self, request, client]; gives ()
    else h e s : Prop)
  then! W.call "_.finish_request(_, _)" [self, request, client]; gives ()
theorem threadRun_only : Only (fun a s R => ThreadRunIs W a s (Ret R) (Err R)) (threadRun W) := by same_p threadRun ThreadRunIs []
/-- If `block_on_close` is true, `vars(self).setdefault('_threads', _Threads())`. A new `threading.Thread` whose target is `process_request_thread` and whose `args` are the request and the address; its `daemon` becomes `daemon_threads`; it is appended to `_threads` and then started. -/
def ThreadProcessIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  after b := W.attr "block_on_close" self; after b := W.truth b; let k := fun u (s : U) => (
    after g := W.attr "process_request_thread" self; after t := W.call "threading.Thread(target=_, args=_)" [g, (W.tup [request, client])]; after d := W.attr "daemon_threads" self;
    put "daemon" t d; after l := W.attr "_threads" self; then! W.call "_.append(_)" [l, t]; then! W.call "_.start()" [t]; gives () : Prop)
  if b = false then
    gives ()
  else
  after v := W.call "vars(_)" [self]; after l := W.call "_Threads()" []; then! W.call "_.setdefault(_, _)" [v, (W.s "_threads"), l]; gives ()
theorem threadProcess_only : Only (fun a s R => ThreadProcessIs W a s (Ret R) (Err R)) (threadProcess W) := by same_p threadProcess ThreadProcessIs []
/-- `server_close` of the next class, and then `join()` of `_threads` -/
def ThreadServerCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "super().server_close()" [self]; after l := W.attr "_threads" self; then! W.call "_.join()" [l]; gives ()
theorem threadServerClose_only : Only (fun a s R => ThreadServerCloseIs W a s (Ret R) (Err R)) (threadServerClose W) := by same_p threadServerClose ThreadServerCloseIs []
/-- `request`, `client_address` and `server` are stored; then `setup()` and `handle()`, and after `handle()`, also if it raises, `finish()`. After an exception of `setup` neither of the two is called. -/
def HandlerInitIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2.1; let server := a.2.2.2
  put "request" self request; put "client_address" self client; put "server" self server; then! W.call "_.setup()" [self]; let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    then! W.call "_.finish()" [self]; gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    then! W.call "_.finish()" [self]; gives () : Prop)
  then! W.call "_.handle()" [self]; gives ()
theorem handlerInit_only : Only (fun a s R => HandlerInitIs W a s (Ret R) (Err R)) (handlerInit W) := by same_p handlerInit HandlerInitIs []
/-- None; no step is made. The body is constant. -/
def HandlerSetupIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem handlerSetup_only : Only (fun a s R => HandlerSetupIs W a s (Ret R) (Err R)) (handlerSetup W) := by same_p handlerSetup HandlerSetupIs []
/-- None; no step is made. The body is constant. -/
def HandlerHandleIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem handlerHandle_only : Only (fun a s R => HandlerHandleIs W a s (Ret R) (Err R)) (handlerHandle W) := by same_p handlerHandle HandlerHandleIs []
/-- None; no step is made. The body is constant. -/
def HandlerFinishIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem handlerFinish_only : Only (fun a s R => HandlerFinishIs W a s (Ret R) (Err R)) (handlerFinish W) := by same_p handlerFinish HandlerFinishIs []
/-- If `timeout` is not None, it is read again, and `settimeout` of `connection` is called with it. -/
def SetTimeoutIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after t := W.attr "timeout" self; if W.isNone t = true then
    gives ()
  else
  after c := W.attr "connection" self; after t := W.attr "timeout" self; then! W.call "_.settimeout(_)" [c, t]; gives ()
theorem setTimeout_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (setTimeout W self s) k h ↔ SetTimeoutIs W h self s k := by
  part_p setTimeout SetTimeoutIs []
/-- If `disable_nagle_algorithm` is true, `setsockopt(IPPROTO_TCP, TCP_NODELAY, True)` of `connection` -/
def NoDelayIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after d := W.attr "disable_nagle_algorithm" self; after b := W.truth d; if b = false then
    gives ()
  else
  after c := W.attr "connection" self; then! W.call "_.setsockopt(_, _, _)" [c, (W.glob "socket.IPPROTO_TCP"), (W.glob "socket.TCP_NODELAY"), (W.bool true)]; gives ()
theorem noDelay_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (noDelay W self s) k h ↔ NoDelayIs W h self s k := by
  part_p noDelay NoDelayIs []
/-- `connection` becomes the request. If `timeout` is not None, `connection.settimeout(timeout)`; if `disable_nagle_algorithm` is true, `connection.setsockopt(IPPROTO_TCP, TCP_NODELAY, True)`. `rfile` is `connection.makefile('rb', rbufsize)`; `wfile` is `_SocketWriter(connection)` if `wbufsize` is equal to 0, else `connection.makefile('wb', wbufsize)`. -/
def StreamSetupIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after r := W.attr "request" self; put "connection" self r; SetTimeoutIs W h self s fun _ s =>
  NoDelayIs W h self s fun _ s =>
  after c := W.attr "connection" self; after v := W.attr "rbufsize" self; after f := W.call "_.makefile(_, _)" [c, (W.s "rb"), v]; put "rfile" self f; after v := W.attr "wbufsize" self;
  after b := W.test "_ == _" [v, (W.int 0)]; if b = true then
    after c := W.attr "connection" self; after f := W.call "_SocketWriter(_)" [c]; put "wfile" self f; gives ()
  else
  after c := W.attr "connection" self; after v := W.attr "wbufsize" self; after f := W.call "_.makefile(_, _)" [c, (W.s "wb"), v]; put "wfile" self f; gives ()
theorem streamSetup_only : Only (fun a s R => StreamSetupIs W a s (Ret R) (Err R)) (streamSetup W) := by same_p streamSetup StreamSetupIs [setTimeout_is, noDelay_is]
/-- If `closed` of `wfile` is false, `flush()` of it, where an OSError is ignored. Then `close()` of `wfile` and of `rfile`; after an exception of the first `rfile` is not closed here. -/
def StreamFinishIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after f := W.attr "wfile" self; after d := W.attr "closed" f; after b := W.truth d; let k := fun u (s : U) => (
    after f := W.attr "wfile" self; then! W.call "_.close()" [f]; after f := W.attr "rfile" self; then! W.call "_.close()" [f]; gives () : Prop)
  if b = true then
    gives ()
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives ()
    else h e s : Prop)
  after f := W.attr "wfile" self; then! W.call "_.flush()" [f]; gives ()
theorem streamFinish_only : Only (fun a s R => StreamFinishIs W a s (Ret R) (Err R)) (streamFinish W) := by same_p streamFinish StreamFinishIs []
/-- `_sock` is the socket. -/
def WriterInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let sock := a.2
  let _ := W
  put "_sock" self sock; gives ()
theorem writerInit_only : Only (fun a s R => WriterInitIs W a s (Ret R) (Err R)) (writerInit W) := by same_p writerInit WriterInitIs []
/-- True; no step is made. The body is constant. -/
def WriterWritableIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives (W.bool true)
theorem writerWritable_only : Only (fun a s R => WriterWritableIs W a s (Ret R) (Err R)) (writerWritable W) := by same_p writerWritable WriterWritableIs []
/-- `sendall(b)` of the socket, and then, with `memoryview(b)` in a `with`, its `nbytes`, so the number of bytes and not of items. An object that has no memoryview is a TypeError only after `sendall`. -/
def WriterWriteIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let b1 := a.2
  after c := W.attr "_sock" self; then! W.call "_.sendall(_)" [c, b1]; after m := W.call "memoryview(_)" [b1]; WithE W h m s (fun r s =>
  gives r) fun view s k h =>
    Go h (W.attr "nbytes" view) s k
theorem writerWrite_only : Only (fun a s R => WriterWriteIs W a s (Ret R) (Err R)) (writerWrite W) := by same_p writerWrite WriterWriteIs []
/-- `fileno()` of the socket -/
def WriterFilenoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "_sock" self; Go h (W.call "_.fileno()" [c]) s k
theorem writerFileno_only : Only (fun a s R => WriterFilenoIs W a s (Ret R) (Err R)) (writerFileno W) := by same_p writerFileno WriterFilenoIs []
/-- `BytesIO` is imported from `io`. The request is unpacked into `packet` and `socket`; `rfile` is a BytesIO of the packet, and `wfile` an empty one. -/
def GramSetupIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.call "from io import BytesIO" []; after r := W.attr "request" self; after p := W.pair r; put "packet" self p.1; put "socket" self p.2; after d := W.attr "packet" self;
  after f := W.call "_(_)" [c, d]; put "rfile" self f; after f := W.call "_()" [c]; put "wfile" self f; gives ()
theorem gramSetup_only : Only (fun a s R => GramSetupIs W a s (Ret R) (Err R)) (gramSetup W) := by same_p gramSetup GramSetupIs []
/-- `sendto` of the socket with all that is in `wfile`, also if that is nothing, and `client_address` -/
def GramFinishIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "socket" self; after f := W.attr "wfile" self; after v := W.call "_.getvalue()" [f]; after a := W.attr "client_address" self; then! W.call "_.sendto(_, _)" [c, v, a];
  gives ()
theorem gramFinish_only : Only (fun a s R => GramFinishIs W a s (Ret R) (Err R)) (gramFinish W) := by same_p gramFinish GramFinishIs []
/-- For a name equal to `__version__`: `_deprecated("__version__", remove=(3, 20))`, imported from `warnings`, and then the text `0.4`. For any other an AttributeError `module 'socketserver' has no attribute <repr of the name>`. -/
def ModGetattrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let name := a
  after b := W.test "_ == _" [name, (W.s "__version__")]; if b = true then
    after d := W.call "from warnings import _deprecated" []; then! W.call "_(_, remove=_)" [d, (W.s "__version__"), (W.tup [W.int 3, W.int 20])]; gives (W.s "0.4")
  else
  after t := W.repr name; h (W.exc "AttributeError" [(W.str (cs "module 'socketserver' has no attribute " ++ t))]) s
theorem modGetattr_only : Only (fun a s R => ModGetattrIs W a s (Ret R) (Err R)) (modGetattr W) := by same_p modGetattr ModGetattrIs []
end
end PyLean.CoreLibs.SockServMod
