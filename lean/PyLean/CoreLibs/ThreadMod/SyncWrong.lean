import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.SyncSpec
import PyLean.CoreLibs.ThreadMod.SyncWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `Semaphore.__init__` that refuses 0 -/
theorem semaphoreInit_wrong1 : Refuted (semaphoreInit_only sW) (semaphoreInit_w1 sW) :=
  bad (semaphoreInit_only sW), ((ob 2), (some (.int 0))), { tape := [err "ValueError" 0] }
/-- A `Semaphore.__init__` that has a lock that one can take twice -/
theorem semaphoreInit_wrong2 : Refuted (semaphoreInit_only sW) (semaphoreInit_w2 sW) :=
  bad (semaphoreInit_only sW), ((ob 2), (some (.int 0))), { tape := [err "ValueError" 0] }
/-- A `Semaphore.__init__` that forgets the value -/
theorem semaphoreInit_wrong3 : Refuted (semaphoreInit_only sW) (semaphoreInit_w3 sW) :=
  bad (semaphoreInit_only sW), ((ob 0), (some (.int 7))), { tape := [ok (ob 5), ok (ob 4), ok (ob 4), ok (ob 3)] }
/-- A `Semaphore.__init__` that does not have the step `Lock()`, as if it gave None, no or 0 -/
theorem semaphoreInit_wrong4 : Refuted (semaphoreInit_only sW) (semaphoreInit (skip "Lock()" sW)) :=
  bad (semaphoreInit_only sW), ((ob 2), (some (.int 0))), { tape := [err "ValueError" 0] }
/-- A `Semaphore.__repr__` that shows the condition -/
theorem semaphoreRepr_wrong1 : Refuted (semaphoreRepr_only sW) (semaphoreRepr_w1 sW) :=
  bad (semaphoreRepr_only sW), (ob 4), { tape := [ok (ob 4), ok (ob 3), { t := cs "" }, ok (ob 1), { t := cs "b/c" }, ok (ob 0), ok (ob 1), { t := cs "a" }, ok (.int 0)] }
/-- A `Semaphore.__repr__` that shows the short name of the class -/
theorem semaphoreRepr_wrong2 : Refuted (semaphoreRepr_only sW) (semaphoreRepr_w2 sW) :=
  bad (semaphoreRepr_only sW), (ob 5), { tape := [ok (ob 2), ok (ob 0), { t := cs "a" }, err "OSError" 0] }
/-- A `Semaphore.__repr__` that does not have the step `id(_)`, as if it gave None, no or 0 -/
theorem semaphoreRepr_wrong3 : Refuted (semaphoreRepr_only sW) (semaphoreRepr (skip "id(_)" sW)) :=
  bad (semaphoreRepr_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 5), { t := cs "" }, ok (ob 2), { t := cs "b/c" }, err "KeyboardInterrupt" 2] }
/-- A `Semaphore.acquire` that lets in any number -/
theorem semaphoreAcquire_wrong1 : Refuted (semaphoreAcquire_only sW 9) (semaphoreAcquire_w1 sW 9) :=
  bad (semaphoreAcquire_only sW 9), ((ob 4), (some (.at 1 [1])), none), { tape := [ok (ob 0), ok (ob 5), ok (.int (-1)), err "KeyboardInterrupt" 1, ok (ob 4)] }
/-- A `Semaphore.acquire` that waits once more with a timeout of 0 -/
theorem semaphoreAcquire_wrong2 : Refuted (semaphoreAcquire_only sW 9) (semaphoreAcquire_w2 sW 9) :=
  bad (semaphoreAcquire_only sW 9), ((ob 0), (some (.at 1 [1])), (some (.int 0))), { tape := [ok (ob 0), ok (ob 1), ok (.int 0), ok (ob 4), ok (.int 1), ok (ob 2), ok (ob 5), ok (.int 0), ok (ob 0), ok (.int 0), ok (ob 2)] }
/-- A `Semaphore.acquire` that gives up when the wait says so, though the value may be there -/
theorem semaphoreAcquire_wrong3 : Refuted (semaphoreAcquire_only sW 9) (semaphoreAcquire_w3 sW 9) :=
  bad (semaphoreAcquire_only sW 9), ((ob 5), (some (.at 1 [1])), none), { tape := [ok (ob 4), ok (ob 1), ok (.int 0), ok (ob 3), ok (ob 1), err "OSError" 0, ok (ob 0)] }
/-- A `Semaphore.acquire` that takes a timeout of 0 for none -/
theorem semaphoreAcquire_wrong4 : Refuted (semaphoreAcquire_only sW 9) (semaphoreAcquire_w4 sW 9) :=
  bad (semaphoreAcquire_only sW 9), ((ob 1), (some (ob 1)), (some (.int 0))), { tape := [no] }
/-- A `Semaphore.acquire` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem semaphoreAcquire_wrong5 : Refuted (semaphoreAcquire_only sW 9) (semaphoreAcquire (skip "_.__enter__()" sW) 9) :=
  bad (semaphoreAcquire_only sW 9), ((ob 1), (some (.at 1 [1])), (some (.int 0))), { tape := [ok (ob 2), err "ValueError" 1] }
/-- A `Semaphore.release` that wakes one for several -/
theorem semaphoreRelease_wrong1 : Refuted (semaphoreRelease_only sW) (semaphoreRelease_w1 sW) :=
  bad (semaphoreRelease_only sW), ((ob 0), (some (.int 7))), { tape := [ok (ob 0), ok (ob 3), ok (.int 1), ok (ob 4), ok (ob 2), ok (ob 2), ok (ob 3)] }
/-- A `Semaphore.release` that adds one for several -/
theorem semaphoreRelease_wrong2 : Refuted (semaphoreRelease_only sW) (semaphoreRelease_w2 sW) :=
  bad (semaphoreRelease_only sW), ((ob 3), (some (.int 7))), { tape := [ok (ob 5), ok (ob 4), ok (ob 1), err "ValueError" 2, ok (ob 1)] }
/-- A `Semaphore.release` that takes 0 -/
theorem semaphoreRelease_wrong3 : Refuted (semaphoreRelease_only sW) (semaphoreRelease_w3 sW) :=
  bad (semaphoreRelease_only sW), ((ob 4), (some (ob 5))), { tape := [yes] }
/-- A `Semaphore.release` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem semaphoreRelease_wrong4 : Refuted (semaphoreRelease_only sW) (semaphoreRelease (skip "_.__enter__()" sW)) :=
  bad (semaphoreRelease_only sW), ((ob 5), (some (.int 1))), { tape := [ok (ob 4), err "KeyboardInterrupt" 1] }
/-- A `Semaphore.__exit__` that keeps its place after an exception -/
theorem semaphoreExit_wrong1 : Refuted (semaphoreExit_only sW) (semaphoreExit_w1 sW) :=
  bad (semaphoreExit_only sW), ((ob 0), (ob 1), (ob 2), (ob 0)), { tape := [ok (ob 5)] }
/-- A `Semaphore.__exit__` that gives what release gives, which could hide the exception -/
theorem semaphoreExit_wrong2 : Refuted (semaphoreExit_only sW) (semaphoreExit_w2 sW) :=
  bad (semaphoreExit_only sW), ((ob 0), (ob 1), (ob 2), (ob 0)), { tape := [ok (ob 5)] }
/-- A `Semaphore.__exit__` that does not have the step `_.release()`, as if it gave None, no or 0 -/
theorem semaphoreExit_wrong3 : Refuted (semaphoreExit_only sW) (semaphoreExit (skip "_.release()" sW)) :=
  bad (semaphoreExit_only sW), ((ob 0), (ob 1), (ob 2), (ob 0)), { tape := [ok (ob 5)] }
/-- A `BoundedSemaphore.__init__` that forgets the bound -/
theorem boundedSemaphoreInit_wrong1 : Refuted (boundedSemaphoreInit_only sW) (boundedSemaphoreInit_w1 sW) :=
  bad (boundedSemaphoreInit_only sW), ((ob 1), (some (.int 0))), { tape := [ok (ob 0), ok (ob 4)] }
/-- A `BoundedSemaphore.__init__` that starts with 0 -/
theorem boundedSemaphoreInit_wrong2 : Refuted (boundedSemaphoreInit_only sW) (boundedSemaphoreInit_w2 sW) :=
  bad (boundedSemaphoreInit_only sW), ((ob 5), (some (.int 7))), { tape := [err "KeyboardInterrupt" 2] }
/-- A `BoundedSemaphore.__init__` that does not have the step `super().__init__(_)`, as if it gave None, no or 0 -/
theorem boundedSemaphoreInit_wrong3 : Refuted (boundedSemaphoreInit_only sW) (boundedSemaphoreInit (skip "super().__init__(_)" sW)) :=
  bad (boundedSemaphoreInit_only sW), ((ob 5), (some (.int 7))), { tape := [err "KeyboardInterrupt" 2] }
/-- A `BoundedSemaphore.__repr__` that turns the numbers round -/
theorem boundedSemaphoreRepr_wrong1 : Refuted (boundedSemaphoreRepr_only sW) (boundedSemaphoreRepr_w1 sW) :=
  bad (boundedSemaphoreRepr_only sW), (ob 5), { tape := [ok (ob 4), ok (ob 0), { t := cs "" }, ok (ob 1), { t := cs "" }, ok (ob 0), ok (ob 1), { t := cs "" }, err "ValueError" 0] }
/-- A `BoundedSemaphore.__repr__` that leaves the bound out -/
theorem boundedSemaphoreRepr_wrong2 : Refuted (boundedSemaphoreRepr_only sW) (boundedSemaphoreRepr_w2 sW) :=
  bad (boundedSemaphoreRepr_only sW), (ob 1), { tape := [ok (ob 4), ok (ob 5), { t := cs "b/c" }, ok (ob 2), { t := cs "b/c" }, ok (ob 0), ok (ob 1), { t := cs "" }, ok (.int 1), ok (.int 1)] }
/-- A `BoundedSemaphore.__repr__` that does not have the step `id(_)`, as if it gave None, no or 0 -/
theorem boundedSemaphoreRepr_wrong3 : Refuted (boundedSemaphoreRepr_only sW) (boundedSemaphoreRepr (skip "id(_)" sW)) :=
  bad (boundedSemaphoreRepr_only sW), (ob 2), { tape := [ok (ob 5), ok (ob 2), { t := cs "b/c" }, ok (ob 0), { t := cs "" }, err "ValueError" 1] }
/-- A `BoundedSemaphore.release` that looks only at the old value -/
theorem boundedSemaphoreRelease_wrong1 : Refuted (boundedSemaphoreRelease_only sW) (boundedSemaphoreRelease_w1 sW) :=
  bad (boundedSemaphoreRelease_only sW), ((ob 5), (some (.int 7))), { tape := [ok (ob 0), ok (ob 2), ok (.int 1), ok (.int 2), ok (ob 2)] }
/-- A `BoundedSemaphore.release` that wakes one for several -/
theorem boundedSemaphoreRelease_wrong2 : Refuted (boundedSemaphoreRelease_only sW) (boundedSemaphoreRelease_w2 sW) :=
  bad (boundedSemaphoreRelease_only sW), ((ob 3), (some (.int 1))), { tape := [ok (ob 4), ok (ob 2), ok (.int 0), ok (.int 3), ok (.int 2), ok (ob 2), ok (ob 0), ok (ob 0), ok (ob 4)] }
/-- A `BoundedSemaphore.release` that does not come back to the first value -/
theorem boundedSemaphoreRelease_wrong3 : Refuted (boundedSemaphoreRelease_only sW) (boundedSemaphoreRelease_w3 sW) :=
  bad (boundedSemaphoreRelease_only sW), ((ob 1), (some (.int 1))), { tape := [ok (ob 2), ok (ob 5), ok (.int 3), ok (ob 2), yes, ok (ob 5)] }
/-- A `BoundedSemaphore.release` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem boundedSemaphoreRelease_wrong4 : Refuted (boundedSemaphoreRelease_only sW) (boundedSemaphoreRelease (skip "_.__enter__()" sW)) :=
  bad (boundedSemaphoreRelease_only sW), ((ob 2), (some (.int 7))), { tape := [ok (ob 1), err "OSError" 0] }
/-- A `Event.__init__` that starts set -/
theorem eventInit_wrong1 : Refuted (eventInit_only sW) (eventInit_w1 sW) :=
  bad (eventInit_only sW), (ob 5), { tape := [ok (ob 4), ok (ob 5), ok (ob 0), err "ValueError" 0] }
/-- A `Event.__init__` that has a lock that one can take twice -/
theorem eventInit_wrong2 : Refuted (eventInit_only sW) (eventInit_w2 sW) :=
  bad (eventInit_only sW), (ob 4), { tape := [err "ValueError" 2] }
/-- A `Event.__init__` that does not have the step `Lock()`, as if it gave None, no or 0 -/
theorem eventInit_wrong3 : Refuted (eventInit_only sW) (eventInit (skip "Lock()" sW)) :=
  bad (eventInit_only sW), (ob 4), { tape := [err "ValueError" 2] }
/-- A `Event.__repr__` that says the opposite -/
theorem eventRepr_wrong1 : Refuted (eventRepr_only sW) (eventRepr_w1 sW) :=
  bad (eventRepr_only sW), (ob 4), { tape := [ok (ob 1), ok (.at 1 [1]), ok (ob 2), { t := cs "b/c" }, ok (ob 5), { t := cs "" }, ok (ob 4), ok (ob 3), { t := cs "b/c" }] }
/-- A `Event.__repr__` that shows the flag -/
theorem eventRepr_wrong2 : Refuted (eventRepr_only sW) (eventRepr_w2 sW) :=
  bad (eventRepr_only sW), (ob 4), { tape := [ok (ob 1), ok (.at 1 [1]), ok (ob 2), { t := cs "b/c" }, ok (ob 5), { t := cs "" }, ok (ob 4), ok (ob 3), { t := cs "b/c" }] }
/-- A `Event.__repr__` that does not have the step `id(_)`, as if it gave None, no or 0 -/
theorem eventRepr_wrong3 : Refuted (eventRepr_only sW) (eventRepr (skip "id(_)" sW)) :=
  bad (eventRepr_only sW), (ob 4), { tape := [ok (ob 1), ok (.at 1 [1]), ok (ob 3), { t := cs "b/c" }, ok (ob 4), { t := cs "" }, err "ValueError" 0] }
/-- A `Event._at_fork_reinit` that clears the flag -/
theorem eventAtForkReinit_wrong1 : Refuted (eventAtForkReinit_only sW) (eventAtForkReinit_w1 sW) :=
  bad (eventAtForkReinit_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 4)] }
/-- A `Event._at_fork_reinit` that keeps the waiters -/
theorem eventAtForkReinit_wrong2 : Refuted (eventAtForkReinit_only sW) (eventAtForkReinit_w2 sW) :=
  bad (eventAtForkReinit_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 4)] }
/-- A `Event._at_fork_reinit` that does not have the step `_._at_fork_reinit()`, as if it gave None, no or 0 -/
theorem eventAtForkReinit_wrong3 : Refuted (eventAtForkReinit_only sW) (eventAtForkReinit (skip "_._at_fork_reinit()" sW)) :=
  bad (eventAtForkReinit_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 4)] }
/-- A `Event.is_set` that takes the lock -/
theorem eventIsSet_wrong1 : Refuted (eventIsSet_only sW) (eventIsSet_w1 sW) :=
  bad (eventIsSet_only sW), (ob 4), { tape := [ok (ob 5)] }
/-- A `Event.is_set` that always says True -/
theorem eventIsSet_wrong2 : Refuted (eventIsSet_only sW) (eventIsSet_w2 sW) :=
  bad (eventIsSet_only sW), (ob 4), { tape := [ok (ob 5)] }
/-- A `Event.is_set` that asks for another attribute than `_flag` -/
theorem eventIsSet_wrong3 : Refuted (eventIsSet_only sW) (eventIsSet (swap "_flag" "other" sW)) :=
  bad (eventIsSet_only sW), (ob 4), { tape := [ok (ob 5)] }
/-- A `Event.isSet` that does not ask a subclass -/
theorem eventIsSetOld_wrong1 : Refuted (eventIsSetOld_only sW) (eventIsSetOld_w1 sW) :=
  bad (eventIsSetOld_only sW), (ob 2), { tape := [ok (ob 1), ok (ob 2), ok (.at 1 [0])] }
/-- A `Event.isSet` that gives None -/
theorem eventIsSetOld_wrong2 : Refuted (eventIsSetOld_only sW) (eventIsSetOld_w2 sW) :=
  bad (eventIsSetOld_only sW), (ob 2), { tape := [ok (ob 1), ok (ob 2), ok (.at 1 [0])] }
/-- A `Event.isSet` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem eventIsSetOld_wrong3 : Refuted (eventIsSetOld_only sW) (eventIsSetOld (skip "import warnings" sW)) :=
  bad (eventIsSetOld_only sW), (ob 4), { tape := [err "OSError" 2] }
/-- A `Event.set` that wakes one -/
theorem eventSet_wrong1 : Refuted (eventSet_only sW) (eventSet_w1 sW) :=
  bad (eventSet_only sW), (ob 2), { tape := [ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 5), ok (ob 2), ok (ob 1)] }
end PyLean.CoreLibs.ThreadMod
