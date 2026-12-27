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

/-- A `_RLock._acquire_restore` that does not wait for the lock -/
theorem rlockAcquireRestore_wrong1 : Refuted (rlockAcquireRestore_only sW) (rlockAcquireRestore_w1 sW) :=
  bad (rlockAcquireRestore_only sW), ((ob 5), (ob 5)), { tape := [ok (ob 3), err "KeyboardInterrupt" 1] }
/-- A `_RLock._acquire_restore` that takes the count for the owner -/
theorem rlockAcquireRestore_wrong2 : Refuted (rlockAcquireRestore_only sW) (rlockAcquireRestore_w2 sW) :=
  bad (rlockAcquireRestore_only sW), ((ob 3), (ob 2)), { tape := [ok (ob 4), ok (ob 1), ok (tupV [(ob 4), (ob 3)]), err "KeyboardInterrupt" 0] }
/-- A `_RLock._acquire_restore` that does not have the step `_.acquire()`, as if it gave None, no or 0 -/
theorem rlockAcquireRestore_wrong3 : Refuted (rlockAcquireRestore_only sW) (rlockAcquireRestore (skip "_.acquire()" sW)) :=
  bad (rlockAcquireRestore_only sW), ((ob 5), (ob 5)), { tape := [ok (ob 3), err "KeyboardInterrupt" 1] }
/-- A `_RLock._release_save` that asks the owner and not the count -/
theorem rlockReleaseSave_wrong1 : Refuted (rlockReleaseSave_only sW) (rlockReleaseSave_w1 sW) :=
  bad (rlockReleaseSave_only sW), (ob 3), { tape := [ok (.int 0)] }
/-- A `_RLock._release_save` that forgets how often the lock was taken -/
theorem rlockReleaseSave_wrong2 : Refuted (rlockReleaseSave_only sW) (rlockReleaseSave_w2 sW) :=
  bad (rlockReleaseSave_only sW), (ob 4), { tape := [ok (.int 1), ok (.int 2), ok (ob 4), ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- A `_RLock._release_save` that keeps the lock -/
theorem rlockReleaseSave_wrong3 : Refuted (rlockReleaseSave_only sW) (rlockReleaseSave_w3 sW) :=
  bad (rlockReleaseSave_only sW), (ob 0), { tape := [ok (.int 3), ok (ob 3), ok (ob 3), ok (ob 1), ok (ob 2), err "ValueError" 1] }
/-- A `_RLock._release_save` that does not have the step `_.release()`, as if it gave None, no or 0 -/
theorem rlockReleaseSave_wrong4 : Refuted (rlockReleaseSave_only sW) (rlockReleaseSave (skip "_.release()" sW)) :=
  bad (rlockReleaseSave_only sW), (ob 4), { tape := [ok (.int 1), ok (.int 2), ok (ob 4), ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- A `_RLock._is_owned` that asks if any thread has the lock -/
theorem rlockIsOwned_wrong1 : Refuted (rlockIsOwned_only sW) (rlockIsOwned_w1 sW) :=
  bad (rlockIsOwned_only sW), (ob 0), { tape := [err "OSError" 1] }
/-- A `_RLock._is_owned` that asks if there is an owner -/
theorem rlockIsOwned_wrong2 : Refuted (rlockIsOwned_only sW) (rlockIsOwned_w2 sW) :=
  bad (rlockIsOwned_only sW), (ob 5), { tape := [ok (ob 4), err "ValueError" 2] }
/-- A `_RLock._is_owned` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem rlockIsOwned_wrong3 : Refuted (rlockIsOwned_only sW) (rlockIsOwned (skip "get_ident()" sW)) :=
  bad (rlockIsOwned_only sW), (ob 5), { tape := [ok (ob 4), err "ValueError" 2] }
/-- A `_RLock._recursion_count` that gives the count of another thread -/
theorem rlockRecursionCount_wrong1 : Refuted (rlockRecursionCount_only sW) (rlockRecursionCount_w1 sW) :=
  bad (rlockRecursionCount_only sW), (ob 4), { tape := [ok (ob 2), ok (ob 2), yes] }
/-- A `_RLock._recursion_count` that gives 1 for each lock that is held -/
theorem rlockRecursionCount_wrong2 : Refuted (rlockRecursionCount_only sW) (rlockRecursionCount_w2 sW) :=
  bad (rlockRecursionCount_only sW), (ob 1), { tape := [ok (ob 4), ok (ob 5), no, ok (ob 3)] }
/-- A `_RLock._recursion_count` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem rlockRecursionCount_wrong3 : Refuted (rlockRecursionCount_only sW) (rlockRecursionCount (skip "get_ident()" sW)) :=
  bad (rlockRecursionCount_only sW), (ob 0), { tape := [ok (ob 4), err "KeyboardInterrupt" 1] }
/-- A `Condition.__init__` that replaces a lock that is false -/
theorem conditionInit_wrong1 : Refuted (conditionInit_only sW) (conditionInit_w1 sW) :=
  bad (conditionInit_only sW), ((ob 3), (some (ob 4))), { tape := [err "KeyboardInterrupt" 2] }
/-- A `Condition.__init__` that makes a lock that one cannot take twice -/
theorem conditionInit_wrong2 : Refuted (conditionInit_only sW) (conditionInit_w2 sW) :=
  bad (conditionInit_only sW), ((ob 1), (some (.at 0 []))), { tape := [err "OSError" 2] }
/-- A `Condition.__init__` that frees an RLock only once -/
theorem conditionInit_wrong3 : Refuted (conditionInit_only sW) (conditionInit_w3 sW) :=
  bad (conditionInit_only sW), ((ob 0), (some (ob 1))), { tape := [ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 1), yes, ok (ob 0), err "KeyboardInterrupt" 2] }
/-- A `Condition.__init__` that asks for another method than the one that it takes -/
theorem conditionInit_wrong4 : Refuted (conditionInit_only sW) (conditionInit_w4 sW) :=
  bad (conditionInit_only sW), ((ob 3), (some (ob 3))), { tape := [ok (ob 2), ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 3), ok (ob 0), ok (ob 2), no, no, no, ok (ob 2), ok (ob 4)] }
/-- A `Condition.__init__` that does not have the step `hasattr(_, '_release_save')`, as if it gave None, no or 0 -/
theorem conditionInit_wrong5 : Refuted (conditionInit_only sW) (conditionInit (skip "hasattr(_, '_release_save')" sW)) :=
  bad (conditionInit_only sW), ((ob 1), none), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 2), err "ValueError" 1] }
/-- A `Condition._at_fork_reinit` that keeps the waiters, whose threads are gone -/
theorem conditionAtForkReinit_wrong1 : Refuted (conditionAtForkReinit_only sW) (conditionAtForkReinit_w1 sW) :=
  bad (conditionAtForkReinit_only sW), (ob 3), { tape := [ok (ob 4), ok (ob 0), err "KeyboardInterrupt" 0] }
/-- A `Condition._at_fork_reinit` that keeps the state of the lock -/
theorem conditionAtForkReinit_wrong2 : Refuted (conditionAtForkReinit_only sW) (conditionAtForkReinit_w2 sW) :=
  bad (conditionAtForkReinit_only sW), (ob 0), { tape := [err "OSError" 2] }
/-- A `Condition._at_fork_reinit` that does not have the step `_._at_fork_reinit()`, as if it gave None, no or 0 -/
theorem conditionAtForkReinit_wrong3 : Refuted (conditionAtForkReinit_only sW) (conditionAtForkReinit (skip "_._at_fork_reinit()" sW)) :=
  bad (conditionAtForkReinit_only sW), (ob 4), { tape := [ok (ob 0), err "OSError" 2] }
/-- A `Condition.__enter__` that gives the condition -/
theorem conditionEnter_wrong1 : Refuted (conditionEnter_only sW) (conditionEnter_w1 sW) :=
  bad (conditionEnter_only sW), (ob 2), { tape := [ok (ob 2), ok (ob 4)] }
/-- A `Condition.__enter__` that does not wait for the lock -/
theorem conditionEnter_wrong2 : Refuted (conditionEnter_only sW) (conditionEnter_w2 sW) :=
  bad (conditionEnter_only sW), (ob 2), { tape := [ok (ob 2), ok (ob 4)] }
/-- A `Condition.__enter__` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem conditionEnter_wrong3 : Refuted (conditionEnter_only sW) (conditionEnter (skip "_.__enter__()" sW)) :=
  bad (conditionEnter_only sW), (ob 2), { tape := [ok (ob 2), ok (ob 4)] }
/-- A `Condition.__exit__` that drops the answer of the lock -/
theorem conditionExit_wrong1 : Refuted (conditionExit_only sW) (conditionExit_w1 sW) :=
  bad (conditionExit_only sW), ((ob 5), (tupV [])), { tape := [ok (ob 4), ok (ob 4)] }
/-- A `Condition.__exit__` that releases the lock by another way and does not pass the exception -/
theorem conditionExit_wrong2 : Refuted (conditionExit_only sW) (conditionExit_w2 sW) :=
  bad (conditionExit_only sW), ((ob 5), (tupV [])), { tape := [ok (ob 4), ok (ob 4)] }
/-- A `Condition.__exit__` that does not have the step `_.__exit__(*_)`, as if it gave None, no or 0 -/
theorem conditionExit_wrong3 : Refuted (conditionExit_only sW) (conditionExit (skip "_.__exit__(*_)" sW)) :=
  bad (conditionExit_only sW), ((ob 5), (tupV [])), { tape := [ok (ob 4), ok (ob 4)] }
/-- A `Condition.__repr__` that shows the waiters -/
theorem conditionRepr_wrong1 : Refuted (conditionRepr_only sW) (conditionRepr_w1 sW) :=
  bad (conditionRepr_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 1), is 2, { t := cs "b/c" }] }
/-- A `Condition.__repr__` that shows itself again -/
theorem conditionRepr_wrong2 : Refuted (conditionRepr_only sW) (conditionRepr_w2 sW) :=
  bad (conditionRepr_only sW), (ob 5), { tape := [err "KeyboardInterrupt" 0] }
/-- A `Condition.__repr__` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem conditionRepr_wrong3 : Refuted (conditionRepr_only sW) (conditionRepr (skip "len(_)" sW)) :=
  bad (conditionRepr_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 1), is 2, { t := cs "b/c" }] }
/-- A `Condition._release_save` that gives what the lock gives -/
theorem conditionReleaseSave_wrong1 : Refuted (conditionReleaseSave_only sW) (conditionReleaseSave_w1 sW) :=
  bad (conditionReleaseSave_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 1)] }
/-- A `Condition._release_save` that keeps the lock -/
theorem conditionReleaseSave_wrong2 : Refuted (conditionReleaseSave_only sW) (conditionReleaseSave_w2 sW) :=
  bad (conditionReleaseSave_only sW), (ob 2), { tape := [err "OSError" 0] }
/-- A `Condition._release_save` that does not have the step `_.release()`, as if it gave None, no or 0 -/
theorem conditionReleaseSave_wrong3 : Refuted (conditionReleaseSave_only sW) (conditionReleaseSave (skip "_.release()" sW)) :=
  bad (conditionReleaseSave_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 1)] }
/-- A `Condition._acquire_restore` that does not wait for the lock -/
theorem conditionAcquireRestore_wrong1 : Refuted (conditionAcquireRestore_only sW) (conditionAcquireRestore_w1 sW) :=
  bad (conditionAcquireRestore_only sW), ((ob 0), (ob 1)), { tape := [ok (ob 0), ok (ob 0)] }
/-- A `Condition._acquire_restore` that gives what the lock gives -/
theorem conditionAcquireRestore_wrong2 : Refuted (conditionAcquireRestore_only sW) (conditionAcquireRestore_w2 sW) :=
  bad (conditionAcquireRestore_only sW), ((ob 0), (ob 1)), { tape := [ok (ob 0), ok (ob 0)] }
/-- A `Condition._acquire_restore` that does not have the step `_.acquire()`, as if it gave None, no or 0 -/
theorem conditionAcquireRestore_wrong3 : Refuted (conditionAcquireRestore_only sW) (conditionAcquireRestore (skip "_.acquire()" sW)) :=
  bad (conditionAcquireRestore_only sW), ((ob 0), (ob 1)), { tape := [ok (ob 0), ok (ob 0)] }
/-- A `Condition._is_owned` that keeps the lock that it has only tried -/
theorem conditionIsOwned_wrong1 : Refuted (conditionIsOwned_only sW) (conditionIsOwned_w1 sW) :=
  bad (conditionIsOwned_only sW), (ob 0), { tape := [ok (ob 3), ok (.at 1 [1]), err "OSError" 2] }
/-- A `Condition._is_owned` that waits for the lock -/
theorem conditionIsOwned_wrong2 : Refuted (conditionIsOwned_only sW) (conditionIsOwned_w2 sW) :=
  bad (conditionIsOwned_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [0])] }
/-- A `Condition._is_owned` that always gives True -/
theorem conditionIsOwned_wrong3 : Refuted (conditionIsOwned_only sW) (conditionIsOwned_w3 sW) :=
  bad (conditionIsOwned_only sW), (ob 0), { tape := [ok (ob 0), ok (.at 1 [1]), ok (ob 2), ok (ob 1)] }
/-- A `Condition._is_owned` that does not have the step `_.acquire(_)`, as if it gave None, no or 0 -/
theorem conditionIsOwned_wrong4 : Refuted (conditionIsOwned_only sW) (conditionIsOwned (skip "_.acquire(_)" sW)) :=
  bad (conditionIsOwned_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [0])] }
/-- A `Condition.wait` that frees the lock before it is among the waiters, so that a notify in between is lost -/
theorem conditionWait_wrong1 : Refuted (conditionWait_only sW) (conditionWait_w1 sW) :=
  bad (conditionWait_only sW), ((ob 4), (some (.int (-1)))), { tape := [ok (.at 1 [1]), ok (ob 5), ok (ob 5), err "KeyboardInterrupt" 2] }
/-- A `Condition.wait` that comes back without the lock -/
theorem conditionWait_wrong2 : Refuted (conditionWait_only sW) (conditionWait_w2 sW) :=
  bad (conditionWait_only sW), ((ob 0), (some (.int 5))), { tape := [ok (.at 1 [1]), ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 3), ok (.at 1 [1]), ok (ob 4)] }
/-- A `Condition.wait` that leaves its waiter behind after a timeout -/
theorem conditionWait_wrong3 : Refuted (conditionWait_only sW) (conditionWait_w3 sW) :=
  bad (conditionWait_only sW), ((ob 0), (some (.int 5))), { tape := [ok (.at 1 [1]), ok (ob 5), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 1), yes] }
/-- A `Condition.wait` that says True after a timeout -/
theorem conditionWait_wrong4 : Refuted (conditionWait_only sW) (conditionWait_w4 sW) :=
  bad (conditionWait_only sW), ((ob 0), (some (.int 5))), { tape := [ok (.at 1 [1]), ok (ob 5), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 1), yes] }
/-- A `Condition.wait` that does not have the step `_._is_owned()`, as if it gave None, no or 0 -/
theorem conditionWait_wrong5 : Refuted (conditionWait_only sW) (conditionWait (skip "_._is_owned()" sW)) :=
  bad (conditionWait_only sW), ((ob 1), (some (.int 0))), { tape := [ok (.at 1 [0])] }
end PyLean.CoreLibs.ThreadMod
