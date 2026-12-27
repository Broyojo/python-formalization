import PyLean.TextLibs.Lg.Tape
import PyLean.TextLibs.Lh.Net
import PyLean.TextLibs.Lh.Queue

/-! The world of Lg/Tape.lean with the exceptions and comparisons that the bodies of Lib/logging/handlers.py meet, and the functions by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.CoreLibs.Cli (cs raise)

/-- `socket.gaierror` and `io.UnsupportedOperation` are OSErrors, the others here only Exceptions. -/
def isExcH (c : String) (v : V) : Bool :=
  match v with
  | .pr (.at _ t) _ =>
    if t = cs "socket.gaierror" then c == "socket.gaierror" || up 8 c "OSError"
    else if t = cs "io.UnsupportedOperation" then c == "io.UnsupportedOperation" || up 8 c "OSError"
    else if t = cs "queue.Empty" then c == "queue.Empty" || up 8 c "Exception"
    else if t = cs "queue.Full" then c == "queue.Full" || up 8 c "Exception"
    else if t = cs "IndexError" then c == "IndexError" || up 8 c "LookupError"
    else Lg.isExcL c v
  | _ => false
def hW : World St V := { lW with
  isExc := isExcH
  pair := fun v => match v with
    | .at 0 _ => raise (excV "TypeError" [tx "cannot unpack non-iterable NoneType object"])
    | v => lW.pair v
  test := fun n a => match n, a with
    | "_ > _", [.int a, .int b] => return a > b
    | "_ >= _", [.int a, .int b] => return a ≥ b
    | "_ <= _", [.int a, .int b] => return a ≤ b
    | "_ != _", [.int a, .int b] => return a ≠ b
    | n, a => lW.test n a
  call := fun n a => match n, a with
    | "_ >= _", [.int a, .int b] => return .at 1 [if a ≥ b then 1 else 0]
    | n, a => lW.call n a }

def fuel : Nat := 200
def elems : V → List V | .pr _ l => l.unlist | _ => []
/-- With the arguments of the case, `.at 12 []` for one that is left out -/
def tableIn (W : World St V) (fn : String) (a : List V) : Option (M St V V) :=
  let v (i : Nat) : V := a.getD i (.at 0 [])
  let o (i : Nat) : Option V := if a.getD i (.at 12 []) = .at 12 [] then none else some (v i)
  let u (m : M St V Unit) : M St V V := do m; return .at 0 []
  match fn with
  | "BaseRotatingHandler.__init__" => u (rotBaseInit W (v 0, ⟨v 1, v 2, o 3, o 4, o 5⟩))
  | "BaseRotatingHandler.emit" => u (rotBaseEmit W (v 0, v 1))
  | "BaseRotatingHandler.rotation_filename" => rotationFilename W (v 0, v 1)
  | "BaseRotatingHandler.rotate" => u (rotate W (v 0, v 1, v 2))
  | "RotatingFileHandler.__init__" => u (sizeInit W (v 0, ⟨v 1, o 2, o 3, o 4, o 5, o 6, o 7⟩))
  | "RotatingFileHandler.doRollover" => u (sizeRollover W fuel (v 0))
  | "RotatingFileHandler.shouldRollover" => sizeShould W (v 0, v 1)
  | "TimedRotatingFileHandler.__init__" => u (timedInit W (v 0, ⟨v 1, o 2, o 3, o 4, o 5, o 6, o 7, o 8, o 9⟩))
  | "TimedRotatingFileHandler.computeRollover" => computeRollover W (v 0, v 1)
  | "TimedRotatingFileHandler.shouldRollover" => timedShould W (v 0, v 1)
  | "TimedRotatingFileHandler.getFilesToDelete" => filesToDelete W fuel (v 0)
  | "TimedRotatingFileHandler.doRollover" => u (timedRollover W fuel (v 0))
  | "WatchedFileHandler.__init__" => u (watchedInit W (v 0, ⟨v 1, o 2, o 3, o 4, o 5⟩))
  | "WatchedFileHandler._statstream" => u (statStream W (v 0))
  | "WatchedFileHandler.reopenIfNeeded" => u (reopenIfNeeded W (v 0))
  | "WatchedFileHandler.emit" => u (watchedEmit W (v 0, v 1))
  | "SocketHandler.__init__" => u (sockInit W (v 0, v 1, v 2))
  | "SocketHandler.makeSocket" => makeSocket W (v 0, o 1)
  | "SocketHandler.createSocket" => u (createSocket W (v 0))
  | "SocketHandler.send" => u (sockSend W (v 0, v 1))
  | "SocketHandler.makePickle" => makePickle W (v 0, v 1)
  | "SocketHandler.handleError" => u (sockError W (v 0, v 1))
  | "SocketHandler.emit" => u (sockEmit W (v 0, v 1))
  | "SocketHandler.close" => u (closeSock W "sock" (v 0))
  | "DatagramHandler.__init__" => u (dgramInit W (v 0, v 1, v 2))
  | "DatagramHandler.makeSocket" => dgramSocket W (v 0)
  | "DatagramHandler.send" => u (dgramSend W (v 0, v 1))
  | "SysLogHandler.__init__" => u (sysInit W (v 0, ⟨o 1, o 2, o 3, o 4⟩))
  | "SysLogHandler._connect_unixsocket" => u (connectUnix W (v 0, v 1))
  | "SysLogHandler.createSocket" => u (sysCreate W fuel (v 0))
  | "SysLogHandler.encodePriority" => encodePriority W (v 0, v 1, v 2)
  | "SysLogHandler.close" => u (closeSock W "socket" (v 0))
  | "SysLogHandler.mapPriority" => mapPriority W (v 0, v 1)
  | "SysLogHandler.emit" => u (sysEmit W (v 0, v 1))
  | "SMTPHandler.__init__" => u (mailInit W (v 0, ⟨v 1, v 2, v 3, v 4, o 5, o 6, o 7⟩))
  | "SMTPHandler.getSubject" => attrOf W "subject" (v 0, v 1)
  | "SMTPHandler.emit" => u (mailEmit W (v 0, v 1))
  | "NTEventLogHandler.__init__" => u (ntInit W (v 0, v 1, o 2, o 3))
  | "NTEventLogHandler._add_source_to_registry" => u (addSource W (v 0, v 1, v 2))
  | "NTEventLogHandler.getMessageID" => constInt W 1 (v 0, v 1)
  | "NTEventLogHandler.getEventCategory" => constInt W 0 (v 0, v 1)
  | "NTEventLogHandler.getEventType" => eventType W (v 0, v 1)
  | "NTEventLogHandler.emit" => u (ntEmit W (v 0, v 1))
  | "NTEventLogHandler.close" => u (ntClose W (v 0))
  | "HTTPHandler.__init__" => u (httpInit W (v 0, ⟨v 1, v 2, o 3, o 4, o 5, o 6⟩))
  | "HTTPHandler.mapLogRecord" => mapRecord W (v 0, v 1)
  | "HTTPHandler.getConnection" => getConnection W (v 0, v 1, v 2)
  | "HTTPHandler.emit" => u (httpEmit W (v 0, v 1))
  | "BufferingHandler.__init__" => u (bufInit W (v 0, v 1))
  | "BufferingHandler.shouldFlush" => bufShould W (v 0, v 1)
  | "BufferingHandler.emit" => u (bufEmit W (v 0, v 1))
  | "BufferingHandler.flush" => u (bufFlush W (v 0))
  | "BufferingHandler.close" => u (bufClose W (v 0))
  | "MemoryHandler.__init__" => u (memInit W (v 0, ⟨v 1, o 2, o 3, o 4⟩))
  | "MemoryHandler.shouldFlush" => memShould W (v 0, v 1)
  | "MemoryHandler.setTarget" => u (setTarget W (v 0, v 1))
  | "MemoryHandler.flush" => u (memFlush W fuel (v 0))
  | "MemoryHandler.close" => u (memClose W (v 0))
  | "QueueHandler.__init__" => u (queueInit W (v 0, v 1))
  | "QueueHandler.enqueue" => u (enqueue W (v 0, v 1))
  | "QueueHandler.prepare" => prepare W (v 0, v 1)
  | "QueueHandler.emit" => u (queueEmit W (v 0, v 1))
  | "QueueListener.__init__" => u (listenerInit W (v 0, v 1, elems (v 2), o 3))
  | "QueueListener.__enter__" => listenerEnter W (v 0)
  | "QueueListener.__exit__" => u (listenerExit W (v 0, elems (v 1)))
  | "QueueListener.dequeue" => dequeue W (v 0, v 1)
  | "QueueListener.start" => u (listenerStart W (v 0))
  | "QueueListener.prepare" => some (listenerPrepare (v 0, v 1))
  | "QueueListener.handle" => u (listenerHandle W fuel (v 0, v 1))
  | "QueueListener._monitor" => u (monitor W fuel (v 0))
  | "QueueListener.enqueue_sentinel" => u (enqueueSentinel W (v 0))
  | "QueueListener.stop" => u (listenerStop W (v 0))
  | _ => none
end PyLean.TextLibs.Lh
