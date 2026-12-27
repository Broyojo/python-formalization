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

/-- A `Event.set` that wakes without the flag -/
theorem eventSet_wrong2 : Refuted (eventSet_only sW) (eventSet_w2 sW) :=
  bad (eventSet_only sW), (ob 3), { tape := [ok (ob 3), ok (ob 1), err "KeyboardInterrupt" 2, ok (ob 5)] }
/-- A `Event.set` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem eventSet_wrong3 : Refuted (eventSet_only sW) (eventSet (skip "_.__enter__()" sW)) :=
  bad (eventSet_only sW), (ob 0), { tape := [ok (ob 4), err "KeyboardInterrupt" 1] }
/-- A `Event.clear` that wakes all -/
theorem eventClear_wrong1 : Refuted (eventClear_only sW) (eventClear_w1 sW) :=
  bad (eventClear_only sW), (ob 1), { tape := [ok (ob 0), ok (ob 3), ok (ob 0), ok (ob 5)] }
/-- A `Event.clear` that does not take the lock -/
theorem eventClear_wrong2 : Refuted (eventClear_only sW) (eventClear_w2 sW) :=
  bad (eventClear_only sW), (ob 0), { tape := [err "OSError" 2] }
/-- A `Event.clear` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem eventClear_wrong3 : Refuted (eventClear_only sW) (eventClear (skip "_.__enter__()" sW)) :=
  bad (eventClear_only sW), (ob 0), { tape := [ok (ob 0), err "ValueError" 2] }
/-- A `Event.wait` that does not pass the timeout on -/
theorem eventWait_wrong1 : Refuted (eventWait_only sW) (eventWait_w1 sW) :=
  bad (eventWait_only sW), ((ob 1), (some (.int 0))), { tape := [ok (ob 5), ok (ob 4), ok (.at 1 [0]), ok (ob 0), ok (ob 2), ok (ob 0)] }
/-- A `Event.wait` that looks at the flag again, which may be cleared by then -/
theorem eventWait_wrong2 : Refuted (eventWait_only sW) (eventWait_w2 sW) :=
  bad (eventWait_only sW), ((ob 1), (some (.int 0))), { tape := [ok (ob 5), ok (ob 4), ok (.at 1 [0]), ok (ob 0), ok (ob 2), ok (ob 0)] }
/-- A `Event.wait` that waits though the flag is set -/
theorem eventWait_wrong3 : Refuted (eventWait_only sW) (eventWait_w3 sW) :=
  bad (eventWait_only sW), ((ob 5), (some (.int 0))), { tape := [ok (ob 0), ok (ob 2), ok (.at 1 [1]), ok (ob 3)] }
/-- A `Event.wait` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem eventWait_wrong4 : Refuted (eventWait_only sW) (eventWait (skip "_.__enter__()" sW)) :=
  bad (eventWait_only sW), ((ob 0), (some (.int 0))), { tape := [ok (ob 3), err "ValueError" 2] }
/-- A `Barrier.__init__` that takes 0 -/
theorem barrierInit_wrong1 : Refuted (barrierInit_only sW) (barrierInit_w1 sW) :=
  bad (barrierInit_only sW), ((ob 4), (ob 1), none, (some (.int 0))), { tape := [err "OSError" 1] }
/-- A `Barrier.__init__` that forgets the timeout -/
theorem barrierInit_wrong2 : Refuted (barrierInit_only sW) (barrierInit_w2 sW) :=
  bad (barrierInit_only sW), ((ob 1), (.int 1), none, (some (.int (-1)))), { tape := [ok (ob 2), ok (ob 0), ok (ob 1), ok (ob 1), err "ValueError" 2] }
/-- A `Barrier.__init__` that starts while it lets threads out -/
theorem barrierInit_wrong3 : Refuted (barrierInit_only sW) (barrierInit_w3 sW) :=
  bad (barrierInit_only sW), ((ob 2), (.int 1), (some (ob 3)), (some (.int 0))), { tape := [ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 0), err "KeyboardInterrupt" 2] }
/-- A `Barrier.__init__` that does not have the step `Lock()`, as if it gave None, no or 0 -/
theorem barrierInit_wrong4 : Refuted (barrierInit_only sW) (barrierInit (skip "Lock()" sW)) :=
  bad (barrierInit_only sW), ((ob 5), (.int 1), none, none), { tape := [err "OSError" 2] }
/-- A `Barrier.__repr__` that says the opposite -/
theorem barrierRepr_wrong1 : Refuted (barrierRepr_only sW) (barrierRepr_w1 sW) :=
  bad (barrierRepr_only sW), (ob 3), { tape := [ok (ob 1), ok (.at 1 [1]), ok (ob 1), { t := cs "b/c" }, ok (ob 3), { t := cs "a" }, ok (ob 4), ok (ob 4), { t := cs "a" }] }
/-- A `Barrier.__repr__` that counts the threads that go out too -/
theorem barrierRepr_wrong2 : Refuted (barrierRepr_only sW) (barrierRepr_w2 sW) :=
  bad (barrierRepr_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 1), no, ok (ob 4), { t := cs "" }, ok (ob 4), { t := cs "a" }, ok (ob 4), ok (ob 3), { t := cs "b/c" }, err "KeyboardInterrupt" 0] }
/-- A `Barrier.__repr__` that does not have the step `id(_)`, as if it gave None, no or 0 -/
theorem barrierRepr_wrong3 : Refuted (barrierRepr_only sW) (barrierRepr (skip "id(_)" sW)) :=
  bad (barrierRepr_only sW), (ob 5), { tape := [ok (ob 0), ok (.at 1 [1]), ok (ob 0), { t := cs "b/c" }, ok (ob 3), { t := cs "" }, err "OSError" 0] }
/-- A `Barrier.wait` that takes 0 for no timeout -/
theorem barrierWait_wrong1 : Refuted (barrierWait_only sW) (barrierWait_w1 sW) :=
  bad (barrierWait_only sW), ((ob 4), (some (.int 0))), { tape := [err "KeyboardInterrupt" 2] }
/-- A `Barrier.wait` that waits for one more -/
theorem barrierWait_wrong2 : Refuted (barrierWait_only sW) (barrierWait_w2 sW) :=
  bad (barrierWait_only sW), ((ob 2), (some (.int (-1)))), { tape := [ok (ob 0), ok (ob 2), ok (ob 4), ok (.int 0), ok (ob 1), ok (ob 5), ok (ob 5), ok (.int 1), ok (ob 5), err "KeyboardInterrupt" 2, ok (ob 2)] }
/-- A `Barrier.wait` that gives the count, which others change -/
theorem barrierWait_wrong3 : Refuted (barrierWait_only sW) (barrierWait_w3 sW) :=
  bad (barrierWait_only sW), ((ob 5), (some (.int 5))), { tape := [ok (ob 4), ok (ob 1), ok (ob 5), ok (.int 0), ok (.int 0), ok (ob 4), ok (.int 0), ok (ob 3), ok (.int 2), ok (ob 1), ok (ob 1), ok (ob 3)] }
/-- A `Barrier.wait` that never opens the barrier again -/
theorem barrierWait_wrong4 : Refuted (barrierWait_only sW) (barrierWait_w4 sW) :=
  bad (barrierWait_only sW), ((ob 2), (some (ob 5))), { tape := [ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 3), ok (.int 2), ok (ob 1), err "OSError" 0, ok (.int 0), ok (ob 2), ok (ob 0), ok (ob 1)] }
/-- A `Barrier.wait` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem barrierWait_wrong5 : Refuted (barrierWait_only sW) (barrierWait (skip "_.__enter__()" sW)) :=
  bad (barrierWait_only sW), ((ob 2), (some (.int (-1)))), { tape := [ok (ob 2), err "ValueError" 2] }
/-- A `Barrier._enter` that waits at a broken barrier -/
theorem barrierEnter_wrong1 : Refuted (barrierEnter_only sW 9) (barrierEnter_w1 sW 9) :=
  bad (barrierEnter_only sW 9), (ob 4), { tape := [ok (.int (-2)), ok (.int (-2))] }
/-- A `Barrier._enter` that takes a barrier that is being reset for a broken one -/
theorem barrierEnter_wrong2 : Refuted (barrierEnter_only sW 9) (barrierEnter_w2 sW 9) :=
  bad (barrierEnter_only sW 9), (ob 1), { tape := [ok (.int (-1)), err "OSError" 0] }
/-- A `Barrier._enter` that raises another class -/
theorem barrierEnter_wrong3 : Refuted (barrierEnter_only sW 9) (barrierEnter_w3 sW 9) :=
  bad (barrierEnter_only sW 9), (ob 4), { tape := [ok (.int (-2)), ok (.int (-2))] }
/-- A `Barrier._enter` that does not have the step `_.wait()`, as if it gave None, no or 0 -/
theorem barrierEnter_wrong4 : Refuted (barrierEnter_only sW 9) (barrierEnter (skip "_.wait()" sW) 9) :=
  bad (barrierEnter_only sW 9), (ob 3), { tape := [ok (.int (-1)), ok (ob 2), err "ValueError" 1] }
/-- A `Barrier._release` that does not call the action -/
theorem barrierRelease_wrong1 : Refuted (barrierRelease_only sW) (barrierRelease_w1 sW) :=
  bad (barrierRelease_only sW), (ob 4), { tape := [ok (ob 1), yes, err "KeyboardInterrupt" 2, ok (ob 1)] }
/-- A `Barrier._release` that leaves the others waiting when the action fails -/
theorem barrierRelease_wrong2 : Refuted (barrierRelease_only sW) (barrierRelease_w2 sW) :=
  bad (barrierRelease_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 2, ok (ob 1)] }
/-- A `Barrier._release` that hides the exception -/
theorem barrierRelease_wrong3 : Refuted (barrierRelease_only sW) (barrierRelease_w3 sW) :=
  bad (barrierRelease_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 2, ok (ob 1)] }
/-- A `Barrier._release` that does not have the step `_.notify_all()`, as if it gave None, no or 0 -/
theorem barrierRelease_wrong4 : Refuted (barrierRelease_only sW) (barrierRelease (skip "_.notify_all()" sW)) :=
  bad (barrierRelease_only sW), (ob 3), { tape := [ok (.at 0 []), ok (ob 0), ok (ob 2), ok (ob 3)] }
/-- A `Barrier._wait` that does not tell the others -/
theorem barrierWaitIn_wrong1 : Refuted (barrierWaitIn_only sW) (barrierWaitIn_w1 sW) :=
  bad (barrierWaitIn_only sW), ((ob 0), (ob 3)), { tape := [ok (ob 2), ok (.at 1 [0]), ok (ob 0)] }
/-- A `Barrier._wait` that takes a broken barrier for an error of its own -/
theorem barrierWaitIn_wrong2 : Refuted (barrierWaitIn_only sW) (barrierWaitIn_w2 sW) :=
  bad (barrierWaitIn_only sW), ((ob 2), (ob 0)), { tape := [ok (ob 4), ok (.at 1 [1]), ok (.int (-2))] }
/-- A `Barrier._wait` that does not have the step `_.wait_for(_, _)`, as if it gave None, no or 0 -/
theorem barrierWaitIn_wrong3 : Refuted (barrierWaitIn_only sW) (barrierWaitIn (skip "_.wait_for(_, _)" sW)) :=
  bad (barrierWaitIn_only sW), ((ob 5), (ob 0)), { tape := [ok (ob 0), err "ValueError" 1] }
/-- A `Barrier._wait.lambda` that does not come back from a broken barrier -/
theorem barrierWaitInLeft_wrong1 : Refuted (barrierWaitInLeft_only sW) (barrierWaitInLeft_w1 sW) :=
  bad (barrierWaitInLeft_only sW), (ob 2), { tape := [ok (.int 5)] }
/-- A `Barrier._wait.lambda` that asks the count, which is never 0 here -/
theorem barrierWaitInLeft_wrong2 : Refuted (barrierWaitInLeft_only sW) (barrierWaitInLeft_w2 sW) :=
  bad (barrierWaitInLeft_only sW), (ob 2), { tape := [ok (.int 5)] }
/-- A `Barrier._wait.lambda` that does not have the step `_ != _`, as if it gave None, no or 0 -/
theorem barrierWaitInLeft_wrong3 : Refuted (barrierWaitInLeft_only sW) (barrierWaitInLeft (skip "_ != _" sW)) :=
  bad (barrierWaitInLeft_only sW), (ob 5), { tape := [ok (ob 0), ok (.at 1 [0])] }
/-- A `Barrier._exit` that lets new threads in while old ones go out -/
theorem barrierExit_wrong1 : Refuted (barrierExit_only sW) (barrierExit_w1 sW) :=
  bad (barrierExit_only sW), (ob 2), { tape := [ok (.int 2)] }
/-- A `Barrier._exit` that repairs a broken barrier -/
theorem barrierExit_wrong2 : Refuted (barrierExit_only sW) (barrierExit_w2 sW) :=
  bad (barrierExit_only sW), (ob 5), { tape := [ok (.int 0), ok (.int (-2))] }
/-- A `Barrier._exit` that leaves those at the door asleep -/
theorem barrierExit_wrong3 : Refuted (barrierExit_only sW) (barrierExit_w3 sW) :=
  bad (barrierExit_only sW), (ob 5), { tape := [ok (.int 0), ok (.int (-1)), ok (ob 5), err "ValueError" 1] }
/-- A `Barrier._exit` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem barrierExit_wrong4 : Refuted (barrierExit_only sW) (barrierExit (skip "_ == _" sW)) :=
  bad (barrierExit_only sW), (ob 4), { tape := [ok (ob 0), no] }
/-- A `Barrier.reset` that leaves a broken barrier broken -/
theorem barrierReset_wrong1 : Refuted (barrierReset_only sW) (barrierReset_w1 sW) :=
  bad (barrierReset_only sW), (ob 3), { tape := [ok (ob 2), ok (ob 5), ok (.int 3), ok (.int (-2)), err "ValueError" 0, ok (ob 1)] }
/-- A `Barrier.reset` that forgets the threads that wait -/
theorem barrierReset_wrong2 : Refuted (barrierReset_only sW) (barrierReset_w2 sW) :=
  bad (barrierReset_only sW), (ob 0), { tape := [ok (ob 3), ok (ob 0), ok (.int (-1)), err "OSError" 0, ok (ob 0)] }
/-- A `Barrier.reset` that leaves the threads asleep -/
theorem barrierReset_wrong3 : Refuted (barrierReset_only sW) (barrierReset_w3 sW) :=
  bad (barrierReset_only sW), (ob 4), { tape := [ok (ob 3), ok (ob 4), ok (.int (-1)), ok (ob 5), err "ValueError" 2, err "KeyboardInterrupt" 0] }
/-- A `Barrier.reset` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem barrierReset_wrong4 : Refuted (barrierReset_only sW) (barrierReset (skip "_.__enter__()" sW)) :=
  bad (barrierReset_only sW), (ob 3), { tape := [ok (ob 2), err "ValueError" 0] }
/-- A `Barrier.abort` that does not take the lock -/
theorem barrierAbort_wrong1 : Refuted (barrierAbort_only sW) (barrierAbort_w1 sW) :=
  bad (barrierAbort_only sW), (ob 0), { tape := [err "OSError" 0] }
/-- A `Barrier.abort` that does not wake the threads -/
theorem barrierAbort_wrong2 : Refuted (barrierAbort_only sW) (barrierAbort_w2 sW) :=
  bad (barrierAbort_only sW), (ob 0), { tape := [ok (ob 5), ok (ob 5), ok (ob 0), ok (ob 2)] }
end PyLean.CoreLibs.ThreadMod
