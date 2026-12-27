import PyLean.TextLibs.Lh.Files

/-!
Lib/logging/handlers.py:1347-1667, CPython 3.15.2: the handlers that keep records in memory or put them in a queue, and QueueListener. The queue, the thread, the lock, the list of the buffer and the target are the outside.
-/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/logging/handlers.py:1353-1359 -/
def bufInit : O × O → M U O Unit := fun (self, capacity) => do
  do_ W "logging.Handler.__init__(_)" [self]
  W.setattr "capacity" self capacity
  W.setattr "buffer" self (← W.call "[]" [])
/-- `len(self.buffer) >= self.capacity`, for its value -/
def full (self : O) : M U O O := do
  let n ← W.num "len(_)" [← W.attr "buffer" self]
  W.call "_ >= _" [W.int n, ← W.attr "capacity" self]
/-- Lib/logging/handlers.py:1361-1368 -/
def bufShould : O × O → M U O O := fun (self, _) => full W self
/-- Lib/logging/handlers.py:1370-1379 -/
def bufEmit : O × O → M U O Unit := fun (self, record) => do
  do_ W "_.append(_)" [← W.attr "buffer" self, record]
  if (← asks W "_.shouldFlush(_)" [self, record]) = true then do_ W "_.flush()" [self]
/-- Lib/logging/handlers.py:1381-1388 -/
def bufFlush : O → M U O Unit := fun self => do withX W (← W.attr "lock" self) fun _ => do do_ W "_.clear()" [← W.attr "buffer" self]
/-- Lib/logging/handlers.py:1390-1399 -/
def bufClose : O → M U O Unit := fun self => finallyX (do_ W "_.flush()" [self]) (do_ W "logging.Handler.close(_)" [self])
structure MemArgs (O : Type) where
  capacity : O
  flushLevel : Option O
  target : Option O
  flushOnClose : Option O
/-- Lib/logging/handlers.py:1407-1425 -/
def memInit : O × MemArgs O → M U O Unit := fun (self, a) => do
  do_ W "BufferingHandler.__init__(_, _)" [self, a.capacity]
  W.setattr "flushLevel" self (a.flushLevel.getD (W.int 40))
  W.setattr "target" self (a.target.getD W.none)
  W.setattr "flushOnClose" self (a.flushOnClose.getD (W.bool true))
/-- Lib/logging/handlers.py:1427-1432 -/
def memShould : O × O → M U O O := fun (self, record) => do
  orV W (← full W self) (do let l ← W.attr "levelno" record; W.call "_ >= _" [l, ← W.attr "flushLevel" self])
/-- Lib/logging/handlers.py:1434-1439 -/
def setTarget : O × O → M U O Unit := fun (self, target) => do withX W (← W.attr "lock" self) fun _ => W.setattr "target" self target
/-- Lib/logging/handlers.py:1441-1453 -/
def memFlush (n : Nat) : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    if (← W.truth (← W.attr "target" self)) = true then
      over W n (← W.attr "buffer" self) () fun _ record => do do_ W "_.handle(_)" [← W.attr "target" self, record]
      do_ W "_.clear()" [← W.attr "buffer" self]
/-- Lib/logging/handlers.py:1455-1466 -/
def memClose : O → M U O Unit := fun self =>
  finallyX (do if (← W.truth (← W.attr "flushOnClose" self)) = true then do_ W "_.flush()" [self])
    (do withX W (← W.attr "lock" self) fun _ => do
      W.setattr "target" self W.none
      do_ W "BufferingHandler.close(_)" [self])

/-! ### QueueHandler and QueueListener -/

/-- Lib/logging/handlers.py:1480-1486 -/
def queueInit : O × O → M U O Unit := fun (self, queue) => do
  do_ W "logging.Handler.__init__(_)" [self]
  W.setattr "queue" self queue
  W.setattr "listener" self W.none
/-- Lib/logging/handlers.py:1488-1496 -/
def enqueue : O × O → M U O Unit := fun (self, record) => do do_ W "_.put_nowait(_)" [← W.attr "queue" self, record]
/-- Lib/logging/handlers.py:1498-1529 -/
def prepare : O × O → M U O O := fun (self, record) => do
  let msg ← W.call "_.format(_)" [self, record]
  let record ← W.call "copy.copy(_)" [record]
  W.setattr "message" record msg
  W.setattr "msg" record msg
  W.setattr "args" record W.none
  W.setattr "exc_info" record W.none
  W.setattr "exc_text" record W.none
  W.setattr "stack_info" record W.none
  return record
/-- Lib/logging/handlers.py:1531-1540 -/
def queueEmit : O × O → M U O Unit := fun (self, record) =>
  tryX (do do_ W "_.enqueue(_)" [self, ← W.call "_.prepare(_)" [self, record]]) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- Lib/logging/handlers.py:1551-1559 -/
def listenerInit : O × O × List O × Option O → M U O Unit := fun (self, queue, handlers, respect) => do
  W.setattr "queue" self queue
  W.setattr "handlers" self (W.tup handlers)
  W.setattr "_thread" self W.none
  W.setattr "respect_handler_level" self (respect.getD (W.bool false))
/-- Lib/logging/handlers.py:1561-1566 -/
def listenerEnter : O → M U O O := fun self => do
  do_ W "_.start()" [self]
  return self
/-- Lib/logging/handlers.py:1568-1572 -/
def listenerExit : O × List O → M U O Unit := fun (self, _) => do_ W "_.stop()" [self]
/-- Lib/logging/handlers.py:1574-1581 -/
def dequeue : O × O → M U O O := fun (self, block) => do W.call "_.get(_)" [← W.attr "queue" self, block]
/-- Lib/logging/handlers.py:1583-1595 -/
def listenerStart : O → M U O Unit := fun self => do
  if W.isNone (← W.attr "_thread" self) = false then fail W "RuntimeError" (cs "Listener already started") else
  let t ← W.call "threading.Thread(target=_)" [← W.attr "_monitor" self]
  W.setattr "_thread" self t
  W.setattr "daemon" t (W.bool true)
  do_ W "_.start()" [t]
/-- Lib/logging/handlers.py:1597-1605 -/
def listenerPrepare : O × O → M U O O := fun (_, record) => return record
/-- Lib/logging/handlers.py:1607-1621 -/
def listenerHandle (n : Nat) : O × O → M U O Unit := fun (self, record) => do
  let record ← W.call "_.prepare(_)" [self, record]
  over W n (← W.attr "handlers" self) () fun _ handler => do
    let process ← if (← W.truth (← W.attr "respect_handler_level" self)) = false then pure true else do
      let l ← W.attr "levelno" record
      asks W "_ >= _" [l, ← W.attr "level" handler]
    if process = true then do_ W "_.handle(_)" [handler, record]
/-- One pass of the loop, Lib/logging/handlers.py:1634-1644. `true`: the loop ends. -/
def monitorStep (self q : O) (done : Bool) : M U O Bool :=
  tryX (do
      let record ← W.call "_.dequeue(_)" [self, W.bool true]
      if W.same record (← W.attr "_sentinel" self) = true then
        if done = true then do_ W "_.task_done()" [q]
        return true
      else
        do_ W "_.handle(_)" [self, record]
        if done = true then do_ W "_.task_done()" [q]
        return false)
    (on W "queue.Empty" fun _ => return true)
/-- Lib/logging/handlers.py:1623-1644 -/
def monitor (n : Nat) : O → M U O Unit := fun self => do
  let q ← W.attr "queue" self
  let done ← W.test "hasattr(_, 'task_done')" [q]
  whileX W (fun _ => do if (← monitorStep W self q done) = true then return .inr () else return .inl ()) n ()
/-- Lib/logging/handlers.py:1646-1654 -/
def enqueueSentinel : O → M U O Unit := fun self => do
  let q ← W.attr "queue" self
  do_ W "_.put_nowait(_)" [q, ← W.attr "_sentinel" self]
/-- Lib/logging/handlers.py:1656-1667 -/
def listenerStop : O → M U O Unit := fun self => do
  if (← W.truth (← W.attr "_thread" self)) = true then
    do_ W "_.enqueue_sentinel()" [self]
    do_ W "_.join()" [← W.attr "_thread" self]
    W.setattr "_thread" self W.none
end
end PyLean.TextLibs.Lh
