import PyLean.TextLibs.Lh.Tape

/-! Functions that a reader of Lib/logging/handlers.py could take for the right ones. Lh/Wrong*.lean shows that none of them fulfils the statement of the function that it is made after. -/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `emit` that writes the record also after a rollover that failed -/
def emitAnyway : O × O → M U O Unit := fun (self, record) => do
  tryX (do if (← asks W "_.shouldRollover(_)" [self, record]) = true then do_ W "_.doRollover()" [self]) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
  do_ W "logging.FileHandler.emit(_, _)" [self, record]
/-- `rotate` that renames without looking whether the source is there -/
def rotateBlind : O × O × O → M U O Unit := fun (self, src, dst) => do
  if (← W.test "callable(_)" [← W.attr "rotator" self]) = false then do_ W "os.rename(_, _)" [src, dst] else do_ W "_(_, _)" [← W.attr "rotator" self, src, dst]
/-- `doRollover` that goes through the files from the first to the last, so that each writes over the next -/
def rolloverUp (n : Nat) : O → M U O Unit := fun self => do
  closeStream W self
  if (← W.test "_ > _" [← W.attr "backupCount" self, W.int 0]) = true then
    over W n (← W.call "range(_, _)" [W.int 1, ← W.attr "backupCount" self]) () fun _ i => shift W self i
    let dfn ← W.call "_.rotation_filename(_)" [self, ← W.call "_ + _" [← W.attr "baseFilename" self, W.s ".1"]]
    do_ W "_.rotate(_, _)" [self, ← W.attr "baseFilename" self, dfn]
  openStream W self
/-- `shouldRollover` that measures the record without its newline -/
def shouldBare : O × O → M U O O := fun (self, record) => do
  if W.isNone (← W.attr "stream" self) = true then W.setattr "stream" self (← W.call "_._open()" [self])
  if (← W.test "_ > _" [← W.attr "maxBytes" self, W.int 0]) = false then return W.bool false else
  let pos ← W.call "_.tell()" [← W.attr "stream" self]
  let e ← W.call "_ + _" [pos, W.int (← W.num "len(_)" [← W.call "_.format(_)" [self, record]])]
  return W.bool (← W.test "_ >= _" [e, ← W.attr "maxBytes" self])
/-- `computeRollover` that does not know of daylight saving time -/
def computePlain : O × O → M U O O := fun (self, now) => do
  let result ← W.call "_ + _" [now, ← W.attr "interval" self]
  if (← Lg.orM (whenIs W self "MIDNIGHT") (weekly W self)) = true then
    let t ← if (← W.truth (← W.attr "utc" self)) = true then W.call "time.gmtime(_)" [now] else W.call "time.localtime(_)" [now]
    let (r, day) ← toNext W self t
    addDays W self day (← W.call "_ + _" [now, r])
  else return result
/-- `getFilesToDelete` that gives the newest files -/
def deleteNewest (n : Nat) : O → M U O O := fun self => do
  let (dir, base) ← W.pair (← W.call "os.path.split(_)" [← W.attr "baseFilename" self])
  let names ← W.call "os.listdir(_)" [dir]
  let result ← if W.isNone (← W.attr "namer" self) = true then matchPlain W n self dir base names else pure []
  if (← W.test "_ < _" [W.int result.length, ← W.attr "backupCount" self]) = true then return W.lst [] else
  W.call "_[_:]" [← W.call "_.sort()" [W.lst result], ← W.attr "backupCount" self]
/-- `doRollover` that writes over a file that has the new name already -/
def timedOver (n : Nat) : O → M U O Unit := fun self => do
  let now ← wholeNow W
  let tt ← startTuple W self now
  let b ← W.call "_ + _" [← W.attr "baseFilename" self, W.s "."]
  let dfn ← W.call "_.rotation_filename(_)" [self, ← W.call "_ + _" [b, ← W.call "time.strftime(_, _)" [← W.attr "suffix" self, tt]]]
  W.setattr "rolloverAt" self (← W.call "_.computeRollover(_)" [self, now])
  if (← asks W "os.path.exists(_)" [dfn]) = true then do_ W "os.remove(_)" [dfn]
  closeStream W self
  do_ W "_.rotate(_, _)" [self, ← W.attr "baseFilename" self, dfn]
  if (← W.test "_ > _" [← W.attr "backupCount" self, W.int 0]) = true then over W n (← W.call "_.getFilesToDelete()" [self]) () fun _ f => do_ W "os.remove(_)" [f]
  openStream W self
/-- `reopenIfNeeded` that opens the file each time -/
def reopenAlways : O → M U O Unit := fun self => do
  if W.isNone (← W.attr "stream" self) = false then
    do_ W "_.flush()" [← W.attr "stream" self]
    do_ W "_.close()" [← W.attr "stream" self]
    W.setattr "stream" self (← W.call "_._open()" [self])
    do_ W "_._statstream()" [self]
/-- `createSocket` that waits by the factor already after the first failure, and with no end to it -/
def createGrow : O → M U O Unit := fun self => do
  let now ← W.call "time.time()" []
  tryX (do W.setattr "sock" self (← W.call "_.makeSocket()" [self]); W.setattr "retryTime" self W.none) (on W "OSError" fun _ => do
    let p ← W.attr "retryPeriod" self
    W.setattr "retryPeriod" self (← W.call "_ * _" [p, ← W.attr "retryFactor" self])
    W.setattr "retryTime" self (← W.call "_ + _" [now, ← W.attr "retryPeriod" self]))
/-- `send` that sends the data once more after an error -/
def sendTwice : O × O → M U O Unit := fun (self, data) => do
  if W.isNone (← W.attr "sock" self) = true then do_ W "_.createSocket()" [self]
  if (← W.truth (← W.attr "sock" self)) = true then
    tryX (do do_ W "_.sendall(_)" [← W.attr "sock" self, data]) (on W "OSError" fun _ => do
      do_ W "_.close()" [← W.attr "sock" self]
      do_ W "_.createSocket()" [self]
      do_ W "_.sendall(_)" [← W.attr "sock" self, data])
/-- `close` that closes the socket before the handler has none, so that a failure leaves the closed one -/
def closeFirst (n : String) : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    if (← W.truth (← W.attr n self)) = true then
      do_ W "_.close()" [← W.attr n self]
      W.setattr n self W.none
    do_ W "logging.Handler.close(_)" [self]
/-- `_connect_unixsocket` that tries a stream also for a type of the program -/
def connectBoth : O × O → M U O Unit := fun (self, address) => do
  let t ← W.attr "socktype" self
  tryType W self address (if W.isNone t = true then W.glob "socket.SOCK_DGRAM" else t) fun _ => tryType W self address (W.glob "socket.SOCK_STREAM") raise
/-- `emit` of SMTPHandler that says `quit` before the message is sent -/
def mailEarly : O × O → M U O Unit := fun (self, record) => tryX (do
  let smtp ← W.call "smtplib.SMTP(_, _, timeout=_)" [← W.attr "mailhost" self, ← W.attr "mailport" self, ← W.attr "timeout" self]
  mailLogin W self smtp
  do_ W "_.quit()" [smtp]) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- `emit` of NTEventLogHandler that does not give the source back after an exception -/
def ntLeak : O × O → M U O Unit := fun (self, record) =>
  tryX (do
      let id ← W.call "_.getMessageID(_)" [self, record]
      let cat ← W.call "_.getEventCategory(_)" [self, record]
      let type ← W.call "_.getEventType(_)" [self, record]
      let msg ← W.call "_.format(_)" [self, record]
      let w ← W.attr "_winapi" self
      let handle ← W.call "_.RegisterEventSource(_, _)" [w, W.none, ← W.attr "appname" self]
      do_ W "_.ReportEvent(_, _, _, _, _)" [← W.attr "_winapi" self, handle, type, cat, id, msg]
      do_ W "_.DeregisterEventSource(_)" [← W.attr "_winapi" self, handle])
    (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- `close` of BufferingHandler that does not end the handler after an exception of `flush` -/
def closeIfFlushed : O → M U O Unit := fun self => do do_ W "_.flush()" [self]; do_ W "logging.Handler.close(_)" [self]
/-- `flush` of MemoryHandler that empties the buffer also without a target -/
def flushLoses (n : Nat) : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    if (← W.truth (← W.attr "target" self)) = true then over W n (← W.attr "buffer" self) () fun _ record => do do_ W "_.handle(_)" [← W.attr "target" self, record]
    do_ W "_.clear()" [← W.attr "buffer" self]
/-- `flush` of MemoryHandler that asks for the target once -/
def flushOnce (n : Nat) : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    let t ← W.attr "target" self
    if (← W.truth t) = true then
      over W n (← W.attr "buffer" self) () fun _ record => do_ W "_.handle(_)" [t, record]
      do_ W "_.clear()" [← W.attr "buffer" self]
/-- `close` of MemoryHandler that takes the target away before the flush -/
def closeUntarget : O → M U O Unit := fun self => do
  W.setattr "target" self W.none
  if (← W.truth (← W.attr "flushOnClose" self)) = true then do_ W "_.flush()" [self]
  do_ W "BufferingHandler.close(_)" [self]
/-- `handle` of QueueListener that goes on with the next handler after an exception -/
def handleAll (n : Nat) : O × O → M U O Unit := fun (self, record) => do
  let record ← W.call "_.prepare(_)" [self, record]
  over W n (← W.attr "handlers" self) () fun _ handler => do
    let process ← if (← W.truth (← W.attr "respect_handler_level" self)) = false then pure true else do
      let l ← W.attr "levelno" record
      asks W "_ >= _" [l, ← W.attr "level" handler]
    if process = true then tryX (do_ W "_.handle(_)" [handler, record]) (on W "Exception" fun _ => return ())
/-- `_monitor` that goes on after an exception of `handle` -/
def monitorOn (n : Nat) : O → M U O Unit := fun self => do
  let q ← W.attr "queue" self
  let done ← W.test "hasattr(_, 'task_done')" [q]
  whileX W (fun _ => tryX (do if (← monitorStep W self q done) = true then return .inr () else return .inl ()) (on W "Exception" fun _ => return .inl ())) n ()
/-- `stop` that does not wait for the thread -/
def stopSoon : O → M U O Unit := fun self => do
  if (← W.truth (← W.attr "_thread" self)) = true then
    do_ W "_.enqueue_sentinel()" [self]
    W.setattr "_thread" self W.none
/-- `start` that keeps the thread only once it runs -/
def startThenKeep : O → M U O Unit := fun self => do
  if W.isNone (← W.attr "_thread" self) = false then fail W "RuntimeError" (cs "Listener already started") else
  let t ← W.call "threading.Thread(target=_)" [← W.attr "_monitor" self]
  W.setattr "daemon" t (W.bool true)
  do_ W "_.start()" [t]
  W.setattr "_thread" self t
end
end PyLean.TextLibs.Lh
