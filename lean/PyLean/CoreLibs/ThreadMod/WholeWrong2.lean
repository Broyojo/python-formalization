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

/-- A `currentThread` that gives None -/
theorem currentThreadOld_wrong1 : Refuted (currentThreadOld_only sW) (currentThreadOld_w1 sW) :=
  bad (currentThreadOld_only sW), (), { tape := [ok (ob 3), ok (ob 3), ok (ob 5)] }
/-- A `currentThread` that gives the main thread -/
theorem currentThreadOld_wrong2 : Refuted (currentThreadOld_only sW) (currentThreadOld_w2 sW) :=
  bad (currentThreadOld_only sW), (), { tape := [ok (ob 3), ok (ob 3), ok (ob 5)] }
/-- A `currentThread` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem currentThreadOld_wrong3 : Refuted (currentThreadOld_only sW) (currentThreadOld (skip "import warnings" sW)) :=
  bad (currentThreadOld_only sW), (), { tape := [err "ValueError" 2] }
/-- A `active_count` that leaves out the threads that are being started -/
theorem activeCount_wrong1 : Refuted (activeCount_only sW) (activeCount_w1 sW) :=
  bad (activeCount_only sW), (), { tape := [ok (ob 2), ok (ob 2), is 2, is 0, ok (ob 4)] }
/-- A `active_count` that does not take the lock -/
theorem activeCount_wrong2 : Refuted (activeCount_only sW) (activeCount_w2 sW) :=
  bad (activeCount_only sW), (), { tape := [err "ValueError" 2] }
/-- A `active_count` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem activeCount_wrong3 : Refuted (activeCount_only sW) (activeCount (skip "len(_)" sW)) :=
  bad (activeCount_only sW), (), { tape := [ok (ob 2), ok (ob 5), err "ValueError" 1, ok (ob 3)] }
/-- A `activeCount` that gives None -/
theorem activeCountOld_wrong1 : Refuted (activeCountOld_only sW) (activeCountOld_w1 sW) :=
  bad (activeCountOld_only sW), (), { tape := [ok (ob 5), ok (ob 1), ok (ob 1)] }
/-- A `activeCount` that leaves out the threads that are being started -/
theorem activeCountOld_wrong2 : Refuted (activeCountOld_only sW) (activeCountOld_w2 sW) :=
  bad (activeCountOld_only sW), (), { tape := [ok (ob 5), ok (ob 1), ok (ob 1)] }
/-- A `activeCount` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem activeCountOld_wrong3 : Refuted (activeCountOld_only sW) (activeCountOld (skip "import warnings" sW)) :=
  bad (activeCountOld_only sW), (), { tape := [err "ValueError" 1] }
/-- A `_enumerate` that turns the lists round -/
theorem enumerateInner_wrong1 : Refuted (enumerateInner_only sW) (enumerateInner_w1 sW) :=
  bad (enumerateInner_only sW), (), { tape := [err "OSError" 0] }
/-- A `_enumerate` that leaves out the threads that are being started -/
theorem enumerateInner_wrong2 : Refuted (enumerateInner_only sW) (enumerateInner_w2 sW) :=
  bad (enumerateInner_only sW), (), { tape := [ok (ob 2), ok (ob 4), err "ValueError" 1] }
/-- A `_enumerate` that does not have the step `list(_)`, as if it gave None, no or 0 -/
theorem enumerateInner_wrong3 : Refuted (enumerateInner_only sW) (enumerateInner (skip "list(_)" sW)) :=
  bad (enumerateInner_only sW), (), { tape := [ok (ob 4), err "OSError" 0] }
/-- A `enumerate` that does not take the lock -/
theorem enumerateAll_wrong1 : Refuted (enumerateAll_only sW) (enumerateAll_w1 sW) :=
  bad (enumerateAll_only sW), (), { tape := [err "ValueError" 0] }
/-- A `enumerate` that leaves out the threads that are being started -/
theorem enumerateAll_wrong2 : Refuted (enumerateAll_only sW) (enumerateAll_w2 sW) :=
  bad (enumerateAll_only sW), (), { tape := [ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 4), err "KeyboardInterrupt" 0, ok (ob 5)] }
/-- A `enumerate` that does not have the step `list(_)`, as if it gave None, no or 0 -/
theorem enumerateAll_wrong3 : Refuted (enumerateAll_only sW) (enumerateAll (skip "list(_)" sW)) :=
  bad (enumerateAll_only sW), (), { tape := [ok (ob 0), ok (ob 3), ok (ob 3), err "OSError" 2, ok (ob 3)] }
/-- A `_register_atexit` that takes a function that nobody will call -/
theorem registerAtexit_wrong1 : Refuted (registerAtexit_only sW) (registerAtexit_w1 sW) :=
  bad (registerAtexit_only sW), ((ob 4), (tupV []), (ob 4)), { tape := [err "KeyboardInterrupt" 0] }
/-- A `_register_atexit` that takes the arguments for the keywords -/
theorem registerAtexit_wrong2 : Refuted (registerAtexit_only sW) (registerAtexit_w2 sW) :=
  bad (registerAtexit_only sW), ((ob 4), (tupV []), (ob 0)), { tape := [ok (.at 1 [0]), ok (ob 0)] }
/-- A `_register_atexit` that calls the function at once -/
theorem registerAtexit_wrong3 : Refuted (registerAtexit_only sW) (registerAtexit_w3 sW) :=
  bad (registerAtexit_only sW), ((ob 4), (tupV []), (ob 0)), { tape := [ok (.at 1 [0]), ok (ob 0)] }
/-- A `_register_atexit` that does not have the step `_SHUTTING_DOWN`, as if it gave None, no or 0 -/
theorem registerAtexit_wrong4 : Refuted (registerAtexit_only sW) (registerAtexit (skip "_SHUTTING_DOWN" sW)) :=
  bad (registerAtexit_only sW), ((ob 4), (tupV []), (ob 4)), { tape := [err "KeyboardInterrupt" 0] }
/-- A `_register_atexit.lambda` that gives the arguments as one -/
theorem registerAtexitCall_wrong1 : Refuted (registerAtexitCall_only sW) (registerAtexitCall_w1 sW) :=
  bad (registerAtexitCall_only sW), ((ob 1), (tupV []), (ob 1)), { tape := [ok (ob 2)] }
/-- A `_register_atexit.lambda` that turns the two round -/
theorem registerAtexitCall_wrong2 : Refuted (registerAtexitCall_only sW) (registerAtexitCall_w2 sW) :=
  bad (registerAtexitCall_only sW), ((ob 1), (tupV []), (ob 1)), { tape := [ok (ob 2)] }
/-- A `_register_atexit.lambda` that does not have the step `_(*_, **_)`, as if it gave None, no or 0 -/
theorem registerAtexitCall_wrong3 : Refuted (registerAtexitCall_only sW) (registerAtexitCall (skip "_(*_, **_)" sW)) :=
  bad (registerAtexitCall_only sW), ((ob 1), (tupV []), (ob 1)), { tape := [ok (ob 2)] }
/-- A `_shutdown` that calls them in the order in which they came -/
theorem shutdownAll_wrong1 : Refuted (shutdownAll_only sW 9) (shutdownAll_w1 sW 9) :=
  bad (shutdownAll_only sW 9), (), { tape := [ok (.at 1 [0]), ok (ob 0), err "ValueError" 0] }
/-- A `_shutdown` that goes on taking functions -/
theorem shutdownAll_wrong2 : Refuted (shutdownAll_only sW 9) (shutdownAll_w2 sW 9) :=
  bad (shutdownAll_only sW 9), (), { tape := [ok (.at 1 [0]), err "KeyboardInterrupt" 2] }
/-- A `_shutdown` that leaves the main thread running for those that join it -/
theorem shutdownAll_wrong3 : Refuted (shutdownAll_only sW 9) (shutdownAll_w3 sW 9) :=
  bad (shutdownAll_only sW 9), (), { tape := [ok (.at 1 [0]), ok (ob 0), ok (ob 4), ok (ob 0), {}, ok (.at 1 [1]), err "KeyboardInterrupt" 1] }
/-- A `_shutdown` that does not have the step `_main_thread._os_thread_handle.is_done()`, as if it gave None, no or 0 -/
theorem shutdownAll_wrong4 : Refuted (shutdownAll_only sW 9) (shutdownAll (skip "_main_thread._os_thread_handle.is_done()" sW) 9) :=
  bad (shutdownAll_only sW 9), (), { tape := [err "OSError" 2] }
/-- A `main_thread` that gives the running thread -/
theorem mainThread_wrong1 : Refuted (mainThread_only sW) (mainThread_w1 sW) :=
  bad (mainThread_only sW), (), { tape := [ok (ob 4)] }
/-- A `main_thread` that looks it up again -/
theorem mainThread_wrong2 : Refuted (mainThread_only sW) (mainThread_w2 sW) :=
  bad (mainThread_only sW), (), { tape := [ok (ob 4)] }
/-- A `main_thread` that does not have the step `_main_thread`, as if it gave None, no or 0 -/
theorem mainThread_wrong3 : Refuted (mainThread_only sW) (mainThread (skip "_main_thread" sW)) :=
  bad (mainThread_only sW), (), { tape := [ok (ob 4)] }
/-- A `_after_fork` that keeps the threads that were being started -/
theorem afterForkAll_wrong1 : Refuted (afterForkAll_only sW 9) (afterForkAll_w1 sW 9) :=
  bad (afterForkAll_only sW 9), (), { tape := [ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 3), ok (ob 0), ok (ob 5), {}, err "ValueError" 0, ok (ob 1)] }
/-- A `_after_fork` that forgets the threads that are no longer active -/
theorem afterForkAll_wrong2 : Refuted (afterForkAll_only sW 9) (afterForkAll_w2 sW 9) :=
  bad (afterForkAll_only sW 9), (), { tape := [ok (ob 3), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 4), ok (ob 1), err "ValueError" 1, ok (ob 3)] }
/-- A `_after_fork` that keeps the old main thread -/
theorem afterForkAll_wrong3 : Refuted (afterForkAll_only sW 9) (afterForkAll_w3 sW 9) :=
  bad (afterForkAll_only sW 9), (), { tape := [ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 0), err "ValueError" 1] }
/-- A `_after_fork` that leaves the locks of the other threads as they are -/
theorem afterForkAll_wrong4 : Refuted (afterForkAll_only sW 9) (afterForkAll_w4 sW 9) :=
  bad (afterForkAll_only sW 9), (), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 1), item (ob 3), ok (ob 0), err "ValueError" 0, ok (ob 4)] }
/-- A `_after_fork` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem afterForkAll_wrong5 : Refuted (afterForkAll_only sW 9) (afterForkAll (skip "get_ident()" sW) 9) :=
  bad (afterForkAll_only sW 9), (), { tape := [ok (ob 0), ok (ob 1), ok (ob 4), err "ValueError" 2] }
end PyLean.CoreLibs.ThreadMod
