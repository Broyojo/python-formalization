import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.Sync

/-! The functions of Sync.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def syncIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "th:Semaphore.__init__" => some (semaphoreInit W (x.v 0, x.o 1))
  | "th:Semaphore.__repr__" => some (semaphoreRepr W (x.v 0))
  | "th:Semaphore.acquire" => some (semaphoreAcquire W fuel (x.v 0, x.o 1, x.o 2))
  | "th:Semaphore.release" => some (semaphoreRelease W (x.v 0, x.o 1))
  | "th:Semaphore.__exit__" => some (semaphoreExit W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "th:BoundedSemaphore.__init__" => some (boundedSemaphoreInit W (x.v 0, x.o 1))
  | "th:BoundedSemaphore.__repr__" => some (boundedSemaphoreRepr W (x.v 0))
  | "th:BoundedSemaphore.release" => some (boundedSemaphoreRelease W (x.v 0, x.o 1))
  | "th:Event.__init__" => some (eventInit W (x.v 0))
  | "th:Event.__repr__" => some (eventRepr W (x.v 0))
  | "th:Event._at_fork_reinit" => some (eventAtForkReinit W (x.v 0))
  | "th:Event.is_set" => some (eventIsSet W (x.v 0))
  | "th:Event.isSet" => some (eventIsSetOld W (x.v 0))
  | "th:Event.set" => some (eventSet W (x.v 0))
  | "th:Event.clear" => some (eventClear W (x.v 0))
  | "th:Event.wait" => some (eventWait W (x.v 0, x.o 1))
  | "th:Barrier.__init__" => some (barrierInit W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "th:Barrier.__repr__" => some (barrierRepr W (x.v 0))
  | "th:Barrier.wait" => some (barrierWait W (x.v 0, x.o 1))
  | "th:Barrier._enter" => some (barrierEnter W fuel (x.v 0))
  | "th:Barrier._release" => some (barrierRelease W (x.v 0))
  | "th:Barrier._wait" => some (barrierWaitIn W (x.v 0, x.v 1))
  | "th:Barrier._wait.lambda" => some (barrierWaitInLeft W (x.v 0))
  | "th:Barrier._exit" => some (barrierExit W (x.v 0))
  | "th:Barrier.reset" => some (barrierReset W (x.v 0))
  | "th:Barrier.abort" => some (barrierAbort W (x.v 0))
  | "th:Barrier._break" => some (barrierBreak W (x.v 0))
  | "th:Barrier.parties" => some (barrierParties W (x.v 0))
  | "th:Barrier.n_waiting" => some (barrierNWaiting W (x.v 0))
  | "th:Barrier.broken" => some (barrierBroken W (x.v 0))
  | _ => none
end PyLean.CoreLibs.ThreadMod
