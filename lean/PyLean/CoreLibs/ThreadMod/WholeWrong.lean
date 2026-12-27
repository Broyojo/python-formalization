import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.WholeSpec
import PyLean.CoreLibs.ThreadMod.WholeWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_make_invoke_excepthook` that does not see that `sys.excepthook` is None -/
theorem makeInvokeExcepthook_wrong1 : Refuted (makeInvokeExcepthook_only sW) (makeInvokeExcepthook_w1 sW) :=
  bad (makeInvokeExcepthook_only sW), (), { tape := [ok (ob 0), ok (.at 0 [])] }
/-- A `_make_invoke_excepthook` that says the wrong name -/
theorem makeInvokeExcepthook_wrong2 : Refuted (makeInvokeExcepthook_only sW) (makeInvokeExcepthook_w2 sW) :=
  bad (makeInvokeExcepthook_only sW), (), { tape := [ok (.at 0 []), ok (ob 0)] }
/-- A `_make_invoke_excepthook` that does not have the step `excepthook`, as if it gave None, no or 0 -/
theorem makeInvokeExcepthook_wrong3 : Refuted (makeInvokeExcepthook_only sW) (makeInvokeExcepthook (skip "excepthook" sW)) :=
  bad (makeInvokeExcepthook_only sW), (), { tape := [err "KeyboardInterrupt" 0] }
/-- A `_make_invoke_excepthook.invoke_excepthook` that calls the hook that was set when the thread was made -/
theorem invokeExcepthook_wrong1 : Refuted (invokeExcepthook_only sW) (invokeExcepthook_w1 sW) :=
  bad (invokeExcepthook_only sW), ((ob 3), (ob 5), (ob 0), (ob 2), (.at 0 []), (ob 4)), { tape := [err "SystemExit" 2] }
/-- A `_make_invoke_excepthook.invoke_excepthook` that loses the place for the message at the end -/
theorem invokeExcepthook_wrong2 : Refuted (invokeExcepthook_only sW) (invokeExcepthook_w2 sW) :=
  bad (invokeExcepthook_only sW), ((ob 0), (ob 3), (ob 3), (ob 1), (.at 0 []), (ob 3)), { tape := [err "OSError" 2, ok (ob 0), err "SystemExit" 2] }
/-- A `_make_invoke_excepthook.invoke_excepthook` that lets most exceptions of the hook out -/
theorem invokeExcepthook_wrong3 : Refuted (invokeExcepthook_only sW) (invokeExcepthook_w3 sW) :=
  bad (invokeExcepthook_only sW), ((ob 5), (ob 5), (ob 2), (ob 4), (.at 0 []), (ob 4)), { tape := [err "OSError" 2, err "SystemExit" 1] }
/-- A `_make_invoke_excepthook.invoke_excepthook` that does not say which thread it was -/
theorem invokeExcepthook_wrong4 : Refuted (invokeExcepthook_only sW) (invokeExcepthook_w4 sW) :=
  bad (invokeExcepthook_only sW), ((ob 3), (ob 0), (ob 3), (ob 5), (ob 4), (ob 2)), { tape := [ok (ob 1), ok (ob 5), ok (tupV [(ob 1)]), err "SystemExit" 2] }
/-- A `_make_invoke_excepthook.invoke_excepthook` that does not have the step `excepthook`, as if it gave None, no or 0 -/
theorem invokeExcepthook_wrong5 : Refuted (invokeExcepthook_only sW) (invokeExcepthook (skip "excepthook" sW)) :=
  bad (invokeExcepthook_only sW), ((ob 3), (ob 5), (ob 0), (ob 2), (.at 0 []), (ob 4)), { tape := [err "SystemExit" 2] }
/-- A `Timer.__init__` that takes a new list in place of an empty one -/
theorem timerInit_wrong1 : Refuted (timerInit_only sW) (timerInit_w1 sW) :=
  bad (timerInit_only sW), ((ob 0), (ob 2), (ob 1), (some (ob 1)), (some (ob 1))), { tape := [ok (ob 4), ok (ob 0), ok (ob 2), err "ValueError" 1] }
/-- A `Timer.__init__` that forgets the interval -/
theorem timerInit_wrong2 : Refuted (timerInit_only sW) (timerInit_w2 sW) :=
  bad (timerInit_only sW), ((ob 4), (ob 1), (ob 0), (some (ob 5)), (some (.at 0 []))), { tape := [ok (ob 2), err "OSError" 0] }
/-- A `Timer.__init__` that loses the keywords -/
theorem timerInit_wrong3 : Refuted (timerInit_only sW) (timerInit_w3 sW) :=
  bad (timerInit_only sW), ((ob 5), (ob 2), (ob 1), (some (.at 0 [])), (some (ob 3))), { tape := [ok (ob 1), ok (ob 0), ok (ob 4), ok (ob 1), ok (ob 2), err "ValueError" 0] }
/-- A `Timer.__init__` that does not have the step `Thread.__init__(_)`, as if it gave None, no or 0 -/
theorem timerInit_wrong4 : Refuted (timerInit_only sW) (timerInit (skip "Thread.__init__(_)" sW)) :=
  bad (timerInit_only sW), ((ob 5), (ob 5), (ob 3), none, (some (.at 0 []))), { tape := [err "ValueError" 1] }
/-- A `Timer.cancel` that does nothing -/
theorem timerCancel_wrong1 : Refuted (timerCancel_only sW) (timerCancel_w1 sW) :=
  bad (timerCancel_only sW), (ob 5), { tape := [err "OSError" 1] }
/-- A `Timer.cancel` that only asks -/
theorem timerCancel_wrong2 : Refuted (timerCancel_only sW) (timerCancel_w2 sW) :=
  bad (timerCancel_only sW), (ob 4), { tape := [ok (ob 4), ok (ob 4)] }
/-- A `Timer.cancel` that does not have the step `_.set()`, as if it gave None, no or 0 -/
theorem timerCancel_wrong3 : Refuted (timerCancel_only sW) (timerCancel (skip "_.set()" sW)) :=
  bad (timerCancel_only sW), (ob 4), { tape := [ok (ob 4), ok (ob 4)] }
/-- A `Timer.run` that calls the function after a cancel -/
theorem timerRun_wrong1 : Refuted (timerRun_only sW) (timerRun_w1 sW) :=
  bad (timerRun_only sW), (ob 0), { tape := [ok (ob 2), ok (ob 0), ok (ob 0), err "KeyboardInterrupt" 1] }
/-- A `Timer.run` that does not wait -/
theorem timerRun_wrong2 : Refuted (timerRun_only sW) (timerRun_w2 sW) :=
  bad (timerRun_only sW), (ob 3), { tape := [ok (ob 3), err "OSError" 1] }
/-- A `Timer.run` that loses the keywords -/
theorem timerRun_wrong3 : Refuted (timerRun_only sW) (timerRun_w3 sW) :=
  bad (timerRun_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 4), ok (ob 5), ok (ob 0), ok (.at 1 [0]), ok (ob 4), err "KeyboardInterrupt" 1] }
/-- A `Timer.run` that does not have the step `_.wait(_)`, as if it gave None, no or 0 -/
theorem timerRun_wrong4 : Refuted (timerRun_only sW) (timerRun (skip "_.wait(_)" sW)) :=
  bad (timerRun_only sW), (ob 5), { tape := [ok (ob 1), ok (ob 3), err "KeyboardInterrupt" 0] }
/-- A `_MainThread.__init__` that is not started -/
theorem mainThreadInit_wrong1 : Refuted (mainThreadInit_only sW) (mainThreadInit_w1 sW) :=
  bad (mainThreadInit_only sW), (ob 0), { tape := [ok (ob 1), err "ValueError" 1] }
/-- A `_MainThread.__init__` that stands among the threads that have not started -/
theorem mainThreadInit_wrong2 : Refuted (mainThreadInit_only sW) (mainThreadInit_w2 sW) :=
  bad (mainThreadInit_only sW), (ob 5), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 0), ok (.at 0 []), ok (ob 3), ok (ob 2), ok (.at 1 [0]), ok (ob 3), ok (ob 5), err "ValueError" 2, ok (ob 2)] }
/-- A `_MainThread.__init__` that is a daemon thread -/
theorem mainThreadInit_wrong3 : Refuted (mainThreadInit_only sW) (mainThreadInit_w3 sW) :=
  bad (mainThreadInit_only sW), (ob 4), { tape := [err "ValueError" 1] }
/-- A `_MainThread.__init__` that does not have the step `Thread.__init__(_, name=_, daemon=_)`, as if it gave None, no or 0 -/
theorem mainThreadInit_wrong4 : Refuted (mainThreadInit_only sW) (mainThreadInit (skip "Thread.__init__(_, name=_, daemon=_)" sW)) :=
  bad (mainThreadInit_only sW), (ob 4), { tape := [err "ValueError" 1] }
/-- A `_DeleteDummyThreadOnDel.__init__` that is gone at once -/
theorem dummyGuardInit_wrong1 : Refuted (dummyGuardInit_only sW) (dummyGuardInit_w1 sW) :=
  bad (dummyGuardInit_only sW), ((ob 1), (ob 3)), { tape := [ok (ob 1), ok (ob 4), ok (ob 4), ok (ob 1)] }
/-- A `_DeleteDummyThreadOnDel.__init__` that goes past the property -/
theorem dummyGuardInit_wrong2 : Refuted (dummyGuardInit_only sW) (dummyGuardInit_w2 sW) :=
  bad (dummyGuardInit_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 4), err "KeyboardInterrupt" 1] }
/-- A `_DeleteDummyThreadOnDel.__init__` that does not set `_dummy_thread` -/
theorem dummyGuardInit_wrong3 : Refuted (dummyGuardInit_only sW) (dummyGuardInit (skip "_dummy_thread" sW)) :=
  bad (dummyGuardInit_only sW), ((ob 1), (ob 4)), { tape := [err "OSError" 2] }
/-- A `_DeleteDummyThreadOnDel.__del__` that takes out another thread that has the same ident by now -/
theorem dummyGuardDel_wrong1 : Refuted (dummyGuardDel_only sW) (dummyGuardDel_w1 sW) :=
  bad (dummyGuardDel_only sW), ((ob 4), none, none), { tape := [ok (ob 0), ok (ob 2), ok (ob 0), ok (ob 4), ok (ob 2)] }
/-- A `_DeleteDummyThreadOnDel.__del__` that leaves the thread among the running ones -/
theorem dummyGuardDel_wrong2 : Refuted (dummyGuardDel_only sW) (dummyGuardDel_w2 sW) :=
  bad (dummyGuardDel_only sW), ((ob 1), none, none), { tape := [ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 5), err "OSError" 2, err "OSError" 1] }
/-- A `_DeleteDummyThreadOnDel.__del__` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem dummyGuardDel_wrong3 : Refuted (dummyGuardDel_only sW) (dummyGuardDel (skip "_.__enter__()" sW)) :=
  bad (dummyGuardDel_only sW), ((ob 4), (some (ob 5)), none), { tape := [err "OSError" 2] }
/-- A `_DummyThread.__init__` that is a daemon thread where that is not allowed -/
theorem dummyThreadInit_wrong1 : Refuted (dummyThreadInit_only sW) (dummyThreadInit_w1 sW) :=
  bad (dummyThreadInit_only sW), (ob 2), { tape := [ok (ob 4), err "ValueError" 0] }
/-- A `_DummyThread.__init__` that stays among the running threads for ever -/
theorem dummyThreadInit_wrong2 : Refuted (dummyThreadInit_only sW) (dummyThreadInit_w2 sW) :=
  bad (dummyThreadInit_only sW), (ob 5), { tape := [ok (ob 1), ok (.at 1 [1]), ok (ob 5), ok (ob 1), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 1), ok (.at 1 [0]), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 5), ok (ob 2), ok (ob 1)] }
/-- A `_DummyThread.__init__` that has no ident -/
theorem dummyThreadInit_wrong3 : Refuted (dummyThreadInit_only sW) (dummyThreadInit_w3 sW) :=
  bad (dummyThreadInit_only sW), (ob 0), { tape := [ok (tx "Thread-1"), ok (.at 1 [0]), ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 2), err "ValueError" 2] }
/-- A `_DummyThread.__init__` that does not have the step `_newname(_)`, as if it gave None, no or 0 -/
theorem dummyThreadInit_wrong4 : Refuted (dummyThreadInit_only sW) (dummyThreadInit (skip "_newname(_)" sW)) :=
  bad (dummyThreadInit_only sW), (ob 0), { tape := [err "ValueError" 0] }
/-- A `_DummyThread.is_alive` that says False -/
theorem dummyThreadIsAlive_wrong1 : Refuted (dummyThreadIsAlive_only sW) (dummyThreadIsAlive_w1 sW) :=
  bad (dummyThreadIsAlive_only sW), (ob 5), { tape := [ok (ob 5), ok (.at 1 [1])] }
/-- A `_DummyThread.is_alive` that does not ask if it is started -/
theorem dummyThreadIsAlive_wrong2 : Refuted (dummyThreadIsAlive_only sW) (dummyThreadIsAlive_w2 sW) :=
  bad (dummyThreadIsAlive_only sW), (ob 2), { tape := [ok (ob 5), ok (.at 1 [0]), err "ValueError" 1] }
/-- A `_DummyThread.is_alive` that does not have the step `_.is_done()`, as if it gave None, no or 0 -/
theorem dummyThreadIsAlive_wrong3 : Refuted (dummyThreadIsAlive_only sW) (dummyThreadIsAlive (skip "_.is_done()" sW)) :=
  bad (dummyThreadIsAlive_only sW), (ob 5), { tape := [ok (ob 5), ok (.at 1 [1])] }
/-- A `_DummyThread.join` that waits -/
theorem dummyThreadJoin_wrong1 : Refuted (dummyThreadJoin_only sW) (dummyThreadJoin_w1 sW) :=
  bad (dummyThreadJoin_only sW), ((ob 0), (some (.int 5))), { tape := [] }
/-- A `_DummyThread.join` that raises another class -/
theorem dummyThreadJoin_wrong2 : Refuted (dummyThreadJoin_only sW) (dummyThreadJoin_w2 sW) :=
  bad (dummyThreadJoin_only sW), ((ob 0), (some (.int 5))), { tape := [] }
/-- A `_DummyThread._after_fork` that stays a dummy thread -/
theorem dummyThreadAfterFork_wrong1 : Refuted (dummyThreadAfterFork_only sW) (dummyThreadAfterFork_w1 sW) :=
  bad (dummyThreadAfterFork_only sW), ((ob 0), (some (ob 2))), { tape := [err "OSError" 0] }
/-- A `_DummyThread._after_fork` that loses the new ident -/
theorem dummyThreadAfterFork_wrong2 : Refuted (dummyThreadAfterFork_only sW) (dummyThreadAfterFork_w2 sW) :=
  bad (dummyThreadAfterFork_only sW), ((ob 2), (some (ob 2))), { tape := [ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 4)] }
/-- A `_DummyThread._after_fork` that is a daemon thread -/
theorem dummyThreadAfterFork_wrong3 : Refuted (dummyThreadAfterFork_only sW) (dummyThreadAfterFork_w3 sW) :=
  bad (dummyThreadAfterFork_only sW), ((ob 4), (some (ob 0))), { tape := [ok (ob 3), ok (ob 2), err "ValueError" 0] }
/-- A `_DummyThread._after_fork` that does not have the step `Thread._after_fork(_, new_ident=_)`, as if it gave None, no or 0 -/
theorem dummyThreadAfterFork_wrong4 : Refuted (dummyThreadAfterFork_only sW) (dummyThreadAfterFork (skip "Thread._after_fork(_, new_ident=_)" sW)) :=
  bad (dummyThreadAfterFork_only sW), ((ob 4), (some (.at 0 []))), { tape := [ok (ob 4)] }
/-- A `current_thread` that gives None for a thread that it does not know -/
theorem currentThread_wrong1 : Refuted (currentThread_only sW) (currentThread_w1 sW) :=
  bad (currentThread_only sW), (), { tape := [err "KeyError" 0, ok (ob 1)] }
/-- A `current_thread` that lets the KeyError out -/
theorem currentThread_wrong2 : Refuted (currentThread_only sW) (currentThread_w2 sW) :=
  bad (currentThread_only sW), (), { tape := [err "ValueError" 1] }
/-- A `current_thread` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem currentThread_wrong3 : Refuted (currentThread_only sW) (currentThread (skip "get_ident()" sW)) :=
  bad (currentThread_only sW), (), { tape := [err "ValueError" 1] }
end PyLean.CoreLibs.ThreadMod
