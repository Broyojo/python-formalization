import PyLean.TextLibs.Lh.Queue

/-! What BufferingHandler, MemoryHandler, QueueHandler and QueueListener of Lib/logging/handlers.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (Over)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- What `logging.Handler` does at its start; then `capacity`, and a new empty list as `buffer` -/
def BufInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "logging.Handler.__init__(_)" [a.1]; put "capacity" a.1 a.2; after b := W.call "[]" []; put "buffer" a.1 b; gives ()
theorem bufInit_only : Only (fun a s R => BufInitIs W a s (Ret R) (Err R)) (bufInit W) := by same BufInitIs bufInit []
/-- The buffer has `capacity` records or more: the value of the comparison. -/
abbrev FullIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.attr "buffer" self) s fun b s => Go h (W.num "len(_)" [b]) s fun n s => Go h (W.attr "capacity" self) s fun c s => Go h (W.call "_ >= _" [W.int n, c]) s k
/-- That comparison; the record is not looked at. -/
def BufShouldIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := FullIs W h a.1 s k
theorem bufShould_only : Only (fun a s R => BufShouldIs W a s (Ret R) (Err R)) (bufShould W) := by same BufShouldIs bufShould [full]
/-- The record is put at the end of the buffer; then `shouldFlush` is asked with it, and if it says yes `flush` is called. An exception goes on; nothing goes to `handleError`. -/
def BufEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.attr "buffer" a.1; then! W.call "_.append(_)" [b, a.2]; ask b := "_.shouldFlush(_)" [a.1, a.2]; if b = true then (then! W.call "_.flush()" [a.1]; gives ()) else gives ()
theorem bufEmit_only : Only (fun a s R => BufEmitIs W a s (Ret R) (Err R)) (bufEmit W) := by same BufEmitIs bufEmit []
/-- Under the lock the list of the buffer is emptied. -/
def BufFlushIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "lock" self; Within W h l s k fun _ s k h => after b := W.attr "buffer" self; then! W.call "_.clear()" [b]; gives ()
theorem bufFlush_only : Only (fun a s R => BufFlushIs W a s (Ret R) (Err R)) (bufFlush W) := by same BufFlushIs bufFlush []
/-- `flush`, and then, also after an exception of it, what `logging.Handler` does at the end -/
def BufCloseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (k : U → Prop) (s : U) : Prop := then! W.call "logging.Handler.close(_)" [self]; k s
  Go (fun e s => last (h e) s) (W.call "_.flush()" [self]) s fun _ s => last (k ()) s
theorem bufClose_only : Only (fun a s R => BufCloseIs W a s (Ret R) (Err R)) (bufClose W) := by same BufCloseIs bufClose []
/-- What BufferingHandler does at its start with the capacity; the level (40, which is ERROR, if none is given), the target (None) and `flushOnClose` (True) -/
def MemInitIs (a : O × MemArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  then! W.call "BufferingHandler.__init__(_, _)" [self, a.capacity]; put "flushLevel" self (a.flushLevel.getD (W.int 40)); put "target" self (a.target.getD W.none); put "flushOnClose" self (a.flushOnClose.getD (W.bool true)); gives ()
theorem memInit_only : Only (fun a s R => MemInitIs W a s (Ret R) (Err R)) (memInit W) := by same MemInitIs memInit []
/-- The buffer is full, if that is true; else whether the level of the record is `flushLevel` or more -/
def MemShouldIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  FullIs W h a.1 s fun x s => after b := W.truth x; if b = true then gives x else after l := W.attr "levelno" a.2; after f := W.attr "flushLevel" a.1; Go h (W.call "_ >= _" [l, f]) s k
theorem memShould_only : Only (fun a s R => MemShouldIs W a s (Ret R) (Err R)) (memShould W) := by same MemShouldIs memShould [full]
/-- Under the lock the target is set. -/
def SetTargetIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "lock" a.1; Within W h l s k fun _ s k h => Go h (W.setattr "target" a.1 a.2) s k
theorem setTarget_only : Only (fun a s R => SetTargetIs W a s (Ret R) (Err R)) (setTarget W) := by same SetTargetIs setTarget []
/-- Under the lock, with a true target: `handle` of the target, looked up again each time, is called with each record of the buffer in its order; then the buffer is emptied. After an exception of the target the buffer is as it was, with the records that the target has got. Without a
target nothing happens, and the buffer stays. -/
def MemFlushIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "lock" self; Within W h l s k fun _ s k h =>
    after t := W.attr "target" self; after b := W.truth t; if b = true then
      after l := W.attr "buffer" self; Over W h n l () (fun _ r s k => after t := W.attr "target" self; then! W.call "_.handle(_)" [t, r]; gives ()) s fun _ s => after l := W.attr "buffer" self; then! W.call "_.clear()" [l]; gives ()
    else gives ()
theorem memFlush_only (n : Nat) : Only (fun a s R => MemFlushIs W n a s (Ret R) (Err R)) (memFlush W n) := by same MemFlushIs memFlush []
/-- With a true `flushOnClose` `flush` is called. Then, also after an exception of that, under the lock: the target is None, and what BufferingHandler does at the end. -/
def MemCloseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (k' : U → Prop) (s : U) : Prop := after l := W.attr "lock" self; Within W h l s (fun (_ : Unit) s => k' s) fun _ s k h => put "target" self W.none; then! W.call "BufferingHandler.close(_)" [self]; gives ()
  let bad (e : O) (s : U) : Prop := last (h e) s
  Go bad (W.attr "flushOnClose" self) s fun f s => Go bad (W.truth f) s fun b s => if b = true then Go bad (W.call "_.flush()" [self]) s fun _ s => last (k ()) s else last (k ()) s
theorem memClose_only : Only (fun a s R => MemCloseIs W a s (Ret R) (Err R)) (memClose W) := by same MemCloseIs memClose []

/-! ### QueueHandler and QueueListener -/

/-- What `logging.Handler` does at its start; the queue; and no listener -/
def QueueInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "logging.Handler.__init__(_)" [a.1]; put "queue" a.1 a.2; put "listener" a.1 W.none; gives ()
theorem queueInit_only : Only (fun a s R => QueueInitIs W a s (Ret R) (Err R)) (queueInit W) := by same QueueInitIs queueInit []
/-- The record is put in the queue without waiting; `queue.Full` goes on. -/
def EnqueueIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after q := W.attr "queue" a.1; then! W.call "_.put_nowait(_)" [q, a.2]; gives ()
theorem enqueue_only : Only (fun a s R => EnqueueIs W a s (Ret R) (Err R)) (enqueue W) := by same EnqueueIs enqueue []
/-- The record is formatted, which can change it; then a copy of it gets the formatted text as `message` and `msg`, and None as `args`, `exc_info`, `exc_text` and `stack_info`. The copy is the result; nothing is set in the record itself. -/
def PrepareIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "_.format(_)" [a.1, a.2]; after r := W.call "copy.copy(_)" [a.2]; put "message" r m; put "msg" r m; put "args" r W.none; put "exc_info" r W.none; put "exc_text" r W.none; put "stack_info" r W.none; gives r
theorem prepare_only : Only (fun a s R => PrepareIs W a s (Ret R) (Err R)) (prepare W) := by same PrepareIs prepare []
/-- What `prepare` gives for the record is given to `enqueue`. An Exception of the two goes to `handleError` with the record. -/
def QueueEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let bad := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [a.1, a.2]; gives ()) h
  Go bad (W.call "_.prepare(_)" [a.1, a.2]) s fun t s => Go bad (W.call "_.enqueue(_)" [a.1, t]) s fun _ s => gives ()
theorem queueEmit_only : Only (fun a s R => QueueEmitIs W a s (Ret R) (Err R)) (queueEmit W) := by same QueueEmitIs queueEmit []
/-- The queue, the tuple of the handlers in their order, no thread, and `respect_handler_level`, False if it is not given -/
def ListenerInitIs (a : O × O × List O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  put "queue" a.1 a.2.1; put "handlers" a.1 (W.tup a.2.2.1); put "_thread" a.1 W.none; put "respect_handler_level" a.1 (a.2.2.2.getD (W.bool false)); gives ()
theorem listenerInit_only : Only (fun a s R => ListenerInitIs W a s (Ret R) (Err R)) (listenerInit W) := by same ListenerInitIs listenerInit []
/-- `start`, and then the listener itself -/
def ListenerEnterIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_.start()" [self]; gives self
theorem listenerEnter_only : Only (fun a s R => ListenerEnterIs W a s (Ret R) (Err R)) (listenerEnter W) := by same ListenerEnterIs listenerEnter []
/-- `stop`; the exception of the block is not looked at, and as the result is None it goes on. -/
def ListenerExitIs (a : O × List O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_.stop()" [a.1]; gives ()
theorem listenerExit_only : Only (fun a s R => ListenerExitIs W a s (Ret R) (Err R)) (listenerExit W) := by same ListenerExitIs listenerExit []
/-- What `get` of the queue gives for `block` -/
def DequeueIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after q := W.attr "queue" a.1; Go h (W.call "_.get(_)" [q, a.2]) s k
theorem dequeue_only : Only (fun a s R => DequeueIs W a s (Ret R) (Err R)) (dequeue W) := by same DequeueIs dequeue []
/-- With a `_thread` that is not None RuntimeError. Else a new thread for `_monitor` is `_thread`, becomes a daemon, and is started. If it cannot be started, it stays `_thread`. -/
def ListenerStartIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "_thread" self; if W.isNone t = false then raises "RuntimeError" (cs "Listener already started") else
  after m := W.attr "_monitor" self; after t := W.call "threading.Thread(target=_)" [m]; put "_thread" self t; put "daemon" t (W.bool true); then! W.call "_.start()" [t]; gives ()
theorem listenerStart_only : Only (fun a s R => ListenerStartIs W a s (Ret R) (Err R)) (listenerStart W) := by same ListenerStartIs listenerStart []
/-- The record itself; nothing is looked at, and nothing changes. -/
def ListenerPrepareIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives a.2
theorem listenerPrepare_only : Only (fun (a : O × O) (s : U) R => ListenerPrepareIs a s (Ret R) (Err R)) (listenerPrepare (U := U)) := by same ListenerPrepareIs listenerPrepare []
/-- What `prepare` gives for the record goes to `handle` of each handler in its order. With a true `respect_handler_level`, looked up for each handler, only to those whose level is not over that of the record. An exception of a handler goes on, and the handlers after it do not get
the record. -/
def ListenerHandleIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "_.prepare(_)" [a.1, a.2]; after l := W.attr "handlers" a.1; Over W h n l () (fun _ x s k =>
    let go (s : U) : Prop := then! W.call "_.handle(_)" [x, r]; gives ()
    after b := W.attr "respect_handler_level" a.1; after b := W.truth b; if b = false then go s else
    after l := W.attr "levelno" r; after m := W.attr "level" x; ask b := "_ >= _" [l, m]; if b = true then go s else gives ()) s k
theorem listenerHandle_only (n : Nat) : Only (fun a s R => ListenerHandleIs W n a s (Ret R) (Err R)) (listenerHandle W n) := by same ListenerHandleIs listenerHandle []
/-- One record, waited for: the sentinel ends the loop, any other goes to `handle`. After each of the two `task_done` of the queue is called, if the queue has one. `queue.Empty`, of any of these, ends the loop; any other exception, also one of a handler, goes on, and so ends the
thread, without `task_done` for that record. -/
def MonitorStepIs (h : O → U → Prop) (self q : O) (done : Bool) (s : U) (k : Bool → U → Prop) : Prop :=
  let h := Exc W "queue.Empty" (fun _ s => gives true) h
  let last (b : Bool) (s : U) : Prop := if done = true then (then! W.call "_.task_done()" [q]; gives b) else gives b
  after r := W.call "_.dequeue(_)" [self, W.bool true]; after x := W.attr "_sentinel" self; if W.same r x = true then last true s else then! W.call "_.handle(_)" [self, r]; last false s
theorem monitorStep_is {h : O → U → Prop} {self q : O} {d : Bool} {s : U} {k : Bool → U → Prop} : Tries (monitorStep W self q d s) k h ↔ MonitorStepIs W h self q d s k := by unfold monitorStep MonitorStepIs; push []
/-- The queue is that of the start, and whether it has `task_done` is looked up once. Then one record after the other, up to the end. -/
def MonitorIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after q := W.attr "queue" self; after d := W.test "hasattr(_, 'task_done')" [q]; While W h (fun (_ : Unit) s (k : Unit ⊕ Unit → U → Prop) => MonitorStepIs W h self q d s fun b s => if b = true then gives (.inr ()) else gives (.inl ())) n () s k
theorem monitor_only (n : Nat) : Only (fun a s R => MonitorIs W n a s (Ret R) (Err R)) (monitor W n) := by same MonitorIs monitor [monitorStep_is]
/-- `_sentinel` is put in the queue without waiting; `queue.Full` goes on. -/
def EnqueueSentinelIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after q := W.attr "queue" self; after x := W.attr "_sentinel" self; then! W.call "_.put_nowait(_)" [q, x]; gives ()
theorem enqueueSentinel_only : Only (fun a s R => EnqueueSentinelIs W a s (Ret R) (Err R)) (enqueueSentinel W) := by same EnqueueSentinelIs enqueueSentinel []
/-- Without a true `_thread` nothing. Else `enqueue_sentinel`, then the thread, looked up again, is waited for with no limit, and the listener has none. If the sentinel cannot be put (`queue.Full`), that goes on and the thread goes on too. -/
def ListenerStopIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "_thread" self; after b := W.truth t; if b = true then (then! W.call "_.enqueue_sentinel()" [self]; after t := W.attr "_thread" self; then! W.call "_.join()" [t]; put "_thread" self W.none; gives ()) else gives ()
theorem listenerStop_only : Only (fun a s R => ListenerStopIs W a s (Ret R) (Err R)) (listenerStop W) := by same ListenerStopIs listenerStop []
end
end PyLean.TextLibs.Lh
