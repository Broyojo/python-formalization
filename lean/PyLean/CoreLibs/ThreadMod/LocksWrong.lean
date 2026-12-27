import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.LocksSpec
import PyLean.CoreLibs.ThreadMod.LocksWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `setprofile` that forgets the function -/
theorem setprofile_wrong1 : Refuted (setprofile_only sW) (setprofile_w1 sW) :=
  bad (setprofile_only sW), (ob 3), { tape := [ok (ob 2)] }
/-- A `setprofile` that sets the hook of the running thread too -/
theorem setprofile_wrong2 : Refuted (setprofile_only sW) (setprofile_w2 sW) :=
  bad (setprofile_only sW), (ob 3), { tape := [ok (ob 2)] }
/-- A `setprofile` that does not have the step `_profile_hook = _`, as if it gave None, no or 0 -/
theorem setprofile_wrong3 : Refuted (setprofile_only sW) (setprofile (skip "_profile_hook = _" sW)) :=
  bad (setprofile_only sW), (ob 3), { tape := [ok (ob 2)] }
/-- A `setprofile_all_threads` that sets only the hook of the running thread -/
theorem setprofileAllThreads_wrong1 : Refuted (setprofileAllThreads_only sW) (setprofileAllThreads_w1 sW) :=
  bad (setprofileAllThreads_only sW), (ob 0), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `setprofile_all_threads` that stores the function as the trace hook -/
theorem setprofileAllThreads_wrong2 : Refuted (setprofileAllThreads_only sW) (setprofileAllThreads_w2 sW) :=
  bad (setprofileAllThreads_only sW), (ob 2), { tape := [err "KeyboardInterrupt" 0] }
/-- A `setprofile_all_threads` that does not have the step `setprofile(_)`, as if it gave None, no or 0 -/
theorem setprofileAllThreads_wrong3 : Refuted (setprofileAllThreads_only sW) (setprofileAllThreads (skip "setprofile(_)" sW)) :=
  bad (setprofileAllThreads_only sW), (ob 2), { tape := [err "KeyboardInterrupt" 0] }
/-- A `getprofile` that gives the trace hook -/
theorem getprofile_wrong1 : Refuted (getprofile_only sW) (getprofile_w1 sW) :=
  bad (getprofile_only sW), (), { tape := [ok (ob 2)] }
/-- A `getprofile` that always gives None -/
theorem getprofile_wrong2 : Refuted (getprofile_only sW) (getprofile_w2 sW) :=
  bad (getprofile_only sW), (), { tape := [ok (ob 2)] }
/-- A `getprofile` that does not have the step `_profile_hook`, as if it gave None, no or 0 -/
theorem getprofile_wrong3 : Refuted (getprofile_only sW) (getprofile (skip "_profile_hook" sW)) :=
  bad (getprofile_only sW), (), { tape := [ok (ob 2)] }
/-- A `settrace` that forgets the function -/
theorem settrace_wrong1 : Refuted (settrace_only sW) (settrace_w1 sW) :=
  bad (settrace_only sW), (ob 4), { tape := [ok (ob 5)] }
/-- A `settrace` that sets the hook of the running thread too -/
theorem settrace_wrong2 : Refuted (settrace_only sW) (settrace_w2 sW) :=
  bad (settrace_only sW), (ob 4), { tape := [ok (ob 5)] }
/-- A `settrace` that does not have the step `_trace_hook = _`, as if it gave None, no or 0 -/
theorem settrace_wrong3 : Refuted (settrace_only sW) (settrace (skip "_trace_hook = _" sW)) :=
  bad (settrace_only sW), (ob 4), { tape := [ok (ob 5)] }
/-- A `settrace_all_threads` that sets only the hook of the running thread -/
theorem settraceAllThreads_wrong1 : Refuted (settraceAllThreads_only sW) (settraceAllThreads_w1 sW) :=
  bad (settraceAllThreads_only sW), (ob 2), { tape := [ok (ob 1), ok (ob 3)] }
/-- A `settrace_all_threads` that stores the function as the profile hook -/
theorem settraceAllThreads_wrong2 : Refuted (settraceAllThreads_only sW) (settraceAllThreads_w2 sW) :=
  bad (settraceAllThreads_only sW), (ob 3), { tape := [err "KeyboardInterrupt" 2] }
/-- A `settrace_all_threads` that does not have the step `settrace(_)`, as if it gave None, no or 0 -/
theorem settraceAllThreads_wrong3 : Refuted (settraceAllThreads_only sW) (settraceAllThreads (skip "settrace(_)" sW)) :=
  bad (settraceAllThreads_only sW), (ob 3), { tape := [err "KeyboardInterrupt" 2] }
/-- A `gettrace` that gives the profile hook -/
theorem gettrace_wrong1 : Refuted (gettrace_only sW) (gettrace_w1 sW) :=
  bad (gettrace_only sW), (), { tape := [err "OSError" 2] }
/-- A `gettrace` that always gives None -/
theorem gettrace_wrong2 : Refuted (gettrace_only sW) (gettrace_w2 sW) :=
  bad (gettrace_only sW), (), { tape := [err "OSError" 2] }
/-- A `gettrace` that does not have the step `_trace_hook`, as if it gave None, no or 0 -/
theorem gettrace_wrong3 : Refuted (gettrace_only sW) (gettrace (skip "_trace_hook" sW)) :=
  bad (gettrace_only sW), (), { tape := [err "OSError" 2] }
/-- A `RLock` that takes the lock of Python where there is one of C -/
theorem rlockNew_wrong1 : Refuted (rlockNew_only sW) (rlockNew_w1 sW) :=
  bad (rlockNew_only sW), (), { tape := [ok (ob 3), ok (ob 3)] }
/-- A `RLock` that always gives the lock of Python -/
theorem rlockNew_wrong2 : Refuted (rlockNew_only sW) (rlockNew_w2 sW) :=
  bad (rlockNew_only sW), (), { tape := [ok (ob 3), ok (ob 3)] }
/-- A `RLock` that does not have the step `_CRLock`, as if it gave None, no or 0 -/
theorem rlockNew_wrong3 : Refuted (rlockNew_only sW) (rlockNew (skip "_CRLock" sW)) :=
  bad (rlockNew_only sW), (), { tape := [err "KeyboardInterrupt" 2] }
/-- A `_RLock.__init__` that starts with a count of 1 -/
theorem rlockInit_wrong1 : Refuted (rlockInit_only sW) (rlockInit_w1 sW) :=
  bad (rlockInit_only sW), (ob 1), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 2)] }
/-- A `_RLock.__init__` that belongs to the thread that made it -/
theorem rlockInit_wrong2 : Refuted (rlockInit_only sW) (rlockInit_w2 sW) :=
  bad (rlockInit_only sW), (ob 1), { tape := [ok (ob 4), ok (ob 0), err "OSError" 2] }
/-- A `_RLock.__init__` that does not have the step `_allocate_lock()`, as if it gave None, no or 0 -/
theorem rlockInit_wrong3 : Refuted (rlockInit_only sW) (rlockInit (skip "_allocate_lock()" sW)) :=
  bad (rlockInit_only sW), (ob 0), { tape := [err "OSError" 0] }
/-- A `_RLock.__repr__` that shows the thread, not its name -/
theorem rlockRepr_wrong1 : Refuted (rlockRepr_only sW) (rlockRepr_w1 sW) :=
  bad (rlockRepr_only sW), (ob 4), { tape := [ok (ob 1), ok (ob 2), ok (ob 3), err "ValueError" 0] }
/-- A `_RLock.__repr__` that takes the count for the state of the lock -/
theorem rlockRepr_wrong2 : Refuted (rlockRepr_only sW) (rlockRepr_w2 sW) :=
  bad (rlockRepr_only sW), (ob 3), { tape := [ok (ob 4), err "KeyError" 1, err "KeyError" 1] }
/-- A `_RLock.__repr__` that does not have the step `_[_]`, as if it gave None, no or 0 -/
theorem rlockRepr_wrong3 : Refuted (rlockRepr_only sW) (rlockRepr (skip "_[_]" sW)) :=
  bad (rlockRepr_only sW), (ob 3), { tape := [ok (ob 4), err "KeyError" 1, err "KeyError" 1] }
/-- A `_RLock._at_fork_reinit` that keeps the count -/
theorem rlockAtForkReinit_wrong1 : Refuted (rlockAtForkReinit_only sW) (rlockAtForkReinit_w1 sW) :=
  bad (rlockAtForkReinit_only sW), (ob 4), { tape := [ok (ob 0), ok (ob 3), ok (ob 2), ok (ob 1)] }
/-- A `_RLock._at_fork_reinit` that releases the lock in place of making it new -/
theorem rlockAtForkReinit_wrong2 : Refuted (rlockAtForkReinit_only sW) (rlockAtForkReinit_w2 sW) :=
  bad (rlockAtForkReinit_only sW), (ob 3), { tape := [ok (ob 3), err "OSError" 2] }
/-- A `_RLock._at_fork_reinit` that does not have the step `_._at_fork_reinit()`, as if it gave None, no or 0 -/
theorem rlockAtForkReinit_wrong3 : Refuted (rlockAtForkReinit_only sW) (rlockAtForkReinit (skip "_._at_fork_reinit()" sW)) :=
  bad (rlockAtForkReinit_only sW), (ob 3), { tape := [ok (ob 3), err "OSError" 2] }
/-- A `_RLock.acquire` that does not count the second time -/
theorem rlockAcquire_wrong1 : Refuted (rlockAcquire_only sW) (rlockAcquire_w1 sW) :=
  bad (rlockAcquire_only sW), ((ob 0), (some (ob 1)), (some (.int 0))), { tape := [ok (ob 5), ok (ob 0), yes, err "KeyboardInterrupt" 0] }
/-- A `_RLock.acquire` that does not pass the timeout on -/
theorem rlockAcquire_wrong2 : Refuted (rlockAcquire_only sW) (rlockAcquire_w2 sW) :=
  bad (rlockAcquire_only sW), ((ob 4), (some (ob 1)), (some (.int 0))), { tape := [ok (ob 0), ok (ob 2), no, ok (ob 3), err "ValueError" 0] }
/-- A `_RLock.acquire` that takes itself for the owner when the lock was not free -/
theorem rlockAcquire_wrong3 : Refuted (rlockAcquire_only sW) (rlockAcquire_w3 sW) :=
  bad (rlockAcquire_only sW), ((ob 2), (some (.at 1 [0])), (some (.int 5))), { tape := [ok (ob 2), ok (ob 0), no, ok (ob 2), ok (.at 1 [0])] }
/-- A `_RLock.acquire` that lets every thread in while the lock is held -/
theorem rlockAcquire_wrong4 : Refuted (rlockAcquire_only sW) (rlockAcquire_w4 sW) :=
  bad (rlockAcquire_only sW), ((ob 0), (some (ob 1)), none), { tape := [ok (ob 3), err "KeyboardInterrupt" 1] }
/-- A `_RLock.acquire` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem rlockAcquire_wrong5 : Refuted (rlockAcquire_only sW) (rlockAcquire (skip "get_ident()" sW)) :=
  bad (rlockAcquire_only sW), ((ob 3), (some (.at 1 [0])), (some (.int 5))), { tape := [err "KeyboardInterrupt" 1] }
/-- A `_RLock.release` that frees the lock with the first release -/
theorem rlockRelease_wrong1 : Refuted (rlockRelease_only sW) (rlockRelease_w1 sW) :=
  bad (rlockRelease_only sW), (ob 4), { tape := [ok (ob 1), ok (ob 0), no, ok (.int (-1)), ok (ob 2)] }
/-- A `_RLock.release` that frees the lock before it forgets the owner, which can be the next one by then -/
theorem rlockRelease_wrong2 : Refuted (rlockRelease_only sW) (rlockRelease_w2 sW) :=
  bad (rlockRelease_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 3), no, ok (.int 1), ok (ob 5), err "ValueError" 0] }
/-- A `_RLock.release` that lets another thread release the lock -/
theorem rlockRelease_wrong3 : Refuted (rlockRelease_only sW) (rlockRelease_w3 sW) :=
  bad (rlockRelease_only sW), (ob 5), { tape := [err "OSError" 1] }
/-- A `_RLock.release` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem rlockRelease_wrong4 : Refuted (rlockRelease_only sW) (rlockRelease (skip "get_ident()" sW)) :=
  bad (rlockRelease_only sW), (ob 4), { tape := [ok (ob 4), err "ValueError" 1] }
/-- A `_RLock.__exit__` that keeps the lock after an exception -/
theorem rlockExit_wrong1 : Refuted (rlockExit_only sW) (rlockExit_w1 sW) :=
  bad (rlockExit_only sW), ((ob 5), (ob 3), (ob 0), (ob 2)), { tape := [ok (ob 3)] }
/-- A `_RLock.__exit__` that frees the lock at the inner of two blocks -/
theorem rlockExit_wrong2 : Refuted (rlockExit_only sW) (rlockExit_w2 sW) :=
  bad (rlockExit_only sW), ((ob 5), (ob 3), (ob 0), (ob 2)), { tape := [ok (ob 3)] }
/-- A `_RLock.__exit__` that does not have the step `_.release()`, as if it gave None, no or 0 -/
theorem rlockExit_wrong3 : Refuted (rlockExit_only sW) (rlockExit (skip "_.release()" sW)) :=
  bad (rlockExit_only sW), ((ob 5), (ob 3), (ob 0), (ob 2)), { tape := [ok (ob 3)] }
/-- A `_RLock.locked` that asks if this thread has the lock -/
theorem rlockLocked_wrong1 : Refuted (rlockLocked_only sW) (rlockLocked_w1 sW) :=
  bad (rlockLocked_only sW), (ob 5), { tape := [err "ValueError" 0] }
/-- A `_RLock.locked` that asks the count -/
theorem rlockLocked_wrong2 : Refuted (rlockLocked_only sW) (rlockLocked_w2 sW) :=
  bad (rlockLocked_only sW), (ob 5), { tape := [err "ValueError" 0] }
/-- A `_RLock.locked` that does not have the step `_.locked()`, as if it gave None, no or 0 -/
theorem rlockLocked_wrong3 : Refuted (rlockLocked_only sW) (rlockLocked (skip "_.locked()" sW)) :=
  bad (rlockLocked_only sW), (ob 2), { tape := [ok (ob 0), ok (.at 1 [1])] }
end PyLean.CoreLibs.ThreadMod
