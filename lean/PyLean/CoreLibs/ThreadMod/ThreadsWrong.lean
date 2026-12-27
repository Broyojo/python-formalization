import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.ThreadsSpec
import PyLean.CoreLibs.ThreadMod.ThreadsWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_newname` that leaves the number out -/
theorem newName_wrong1 : Refuted (newName_only sW) (newName_w1 sW) :=
  bad (newName_only sW), (ob 4), { tape := [err "ValueError" 0] }
/-- A `_newname` that always takes 1 -/
theorem newName_wrong2 : Refuted (newName_only sW) (newName_w2 sW) :=
  bad (newName_only sW), (ob 4), { tape := [err "ValueError" 0] }
/-- A `_newname` that does not have the step `_counter()`, as if it gave None, no or 0 -/
theorem newName_wrong3 : Refuted (newName_only sW) (newName (skip "_counter()" sW)) :=
  bad (newName_only sW), (ob 4), { tape := [err "ValueError" 0] }
/-- A `Thread.__init__` that takes daemon=False for no daemon argument -/
theorem threadInit_wrong1 : Refuted (threadInit_only sW) (threadInit_w1 sW) :=
  bad (threadInit_only sW), ((ob 3), none, (some (.at 0 [])), none, (some (ob 5)), (some (ob 1)), (some (.at 1 [0])), (some (ob 0))), { tape := [ok (ob 2), ok (ob 3), ok (ob 2), ok (ob 5), ok (ob 0), err "OSError" 1] }
/-- A `Thread.__init__` that forgets the context -/
theorem threadInit_wrong2 : Refuted (threadInit_only sW) (threadInit_w2 sW) :=
  bad (threadInit_only sW), ((ob 2), (some (.at 0 [])), (some (ob 2)), (some (tx "a")), (some (ob 3)), (some (.at 0 [])), (some (.at 1 [0])), (some (ob 3))), { tape := [ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 0), err "KeyboardInterrupt" 2] }
/-- A `Thread.__init__` that takes a new dict in place of an empty one -/
theorem threadInit_wrong3 : Refuted (threadInit_only sW) (threadInit_w3 sW) :=
  bad (threadInit_only sW), ((ob 2), (some (.at 0 [])), (some (ob 2)), (some (tx "")), none, (some (ob 2)), none, (some (.at 0 []))), { tape := [err "AttributeError" 1] }
/-- A `Thread.__init__` that hides every exception of `__name__` -/
theorem threadInit_wrong4 : Refuted (threadInit_only sW) (threadInit_w4 sW) :=
  bad (threadInit_only sW), ((ob 2), (some (.at 0 [])), (some (ob 4)), (some (.at 0 [])), (some (ob 1)), (some (ob 2)), (some (.at 0 [])), none), { tape := [ok (ob 4), err "OSError" 2] }
/-- A `Thread.__init__` that does not count the thread as one that may be left -/
theorem threadInit_wrong5 : Refuted (threadInit_only sW) (threadInit_w5 sW) :=
  bad (threadInit_only sW), ((ob 1), (some (.at 0 [])), none, (some (tx "a")), none, (some (.at 0 [])), (some (.at 1 [0])), (some (ob 5))), { tape := [ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 3), ok (.at 1 [0]), ok (ob 3), ok (ob 3), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- A `Thread.__init__` that does not have the step `{}`, as if it gave None, no or 0 -/
theorem threadInit_wrong6 : Refuted (threadInit_only sW) (threadInit (skip "{}" sW)) :=
  bad (threadInit_only sW), ((ob 4), (some (.at 0 [])), (some (.at 0 [])), (some (tx "")), none, none, (some (.at 0 [])), (some (ob 5))), { tape := [err "AttributeError" 0] }
/-- A `Thread._after_fork` that asks the handle -/
theorem threadAfterFork_wrong1 : Refuted (threadAfterFork_only sW) (threadAfterFork_w1 sW) :=
  bad (threadAfterFork_only sW), ((ob 1), (some (ob 5))), { tape := [ok (ob 3), ok (ob 1), err "OSError" 2] }
/-- A `Thread._after_fork` that keeps the number of the parent -/
theorem threadAfterFork_wrong2 : Refuted (threadAfterFork_only sW) (threadAfterFork_w2 sW) :=
  bad (threadAfterFork_only sW), ((ob 2), (some (ob 2))), { tape := [ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 0), yes, ok (.at 1 [1]), ok (ob 0)] }
/-- A `Thread._after_fork` that keeps a lock that a dead thread may hold -/
theorem threadAfterFork_wrong3 : Refuted (threadAfterFork_only sW) (threadAfterFork_w3 sW) :=
  bad (threadAfterFork_only sW), ((ob 0), (some (.at 0 []))), { tape := [err "KeyboardInterrupt" 0] }
/-- A `Thread._after_fork` that does not have the step `_._at_fork_reinit()`, as if it gave None, no or 0 -/
theorem threadAfterFork_wrong4 : Refuted (threadAfterFork_only sW) (threadAfterFork (skip "_._at_fork_reinit()" sW)) :=
  bad (threadAfterFork_only sW), ((ob 1), (some (.at 0 []))), { tape := [ok (ob 0), ok (ob 2)] }
/-- A `Thread.__repr__` that leaves an ident of 0 out -/
theorem threadRepr_wrong1 : Refuted (threadRepr_only sW) (threadRepr_w1 sW) :=
  bad (threadRepr_only sW), (ob 2), { tape := [ok (.at 1 [1]), ok (ob 1), ok (.at 1 [1]), ok (ob 3), ok (.at 1 [0]), ok (.at 1 [0]), ok (ob 1), err "ValueError" 2] }
/-- A `Thread.__repr__` that says daemon for the others -/
theorem threadRepr_wrong2 : Refuted (threadRepr_only sW) (threadRepr_w2 sW) :=
  bad (threadRepr_only sW), (ob 0), { tape := [ok (.at 1 [1]), ok (ob 1), ok (.at 1 [0]), ok (ob 3), ok (.at 1 [1]), ok (.at 1 [0]), ok (.at 0 []), ok (ob 0), ok (ob 3), { t := cs "b/c" }, ok (tx "a")] }
/-- A `Thread.__repr__` that never says stopped -/
theorem threadRepr_wrong3 : Refuted (threadRepr_only sW) (threadRepr_w3 sW) :=
  bad (threadRepr_only sW), (ob 0), { tape := [ok (.at 1 [1]), ok (ob 1), ok (.at 1 [0]), ok (ob 3), ok (.at 1 [1]), ok (.at 1 [0]), ok (.at 0 []), ok (ob 0), ok (ob 3), { t := cs "b/c" }, ok (tx "a")] }
/-- A `Thread.__repr__` that does not have the step `_.is_set()`, as if it gave None, no or 0 -/
theorem threadRepr_wrong4 : Refuted (threadRepr_only sW) (threadRepr (skip "_.is_set()" sW)) :=
  bad (threadRepr_only sW), (ob 4), { tape := [ok (.at 1 [1]), ok (ob 4), err "ValueError" 1] }
/-- A `Thread.start` that leaves a thread that did not start in `_limbo` -/
theorem threadStart_wrong1 : Refuted (threadStart_only sW) (threadStart_w1 sW) :=
  bad (threadStart_only sW), (ob 2), { tape := [ok (.at 1 [1]), ok (ob 1), ok (.at 1 [0]), ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 1), err "ValueError" 1, ok (ob 1), ok (ob 2), ok (ob 5), ok (ob 4)] }
/-- A `Thread.start` that does not wait until the thread runs -/
theorem threadStart_wrong2 : Refuted (threadStart_only sW) (threadStart_w2 sW) :=
  bad (threadStart_only sW), (ob 5), { tape := [ok (.at 1 [1]), ok (ob 4), ok (ob 3), no, ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 1), ok (ob 4), err "KeyboardInterrupt" 2] }
/-- A `Thread.start` that does nothing the second time -/
theorem threadStart_wrong3 : Refuted (threadStart_only sW) (threadStart_w3 sW) :=
  bad (threadStart_only sW), (ob 4), { tape := [ok (.at 1 [1]), ok (ob 4), ok (.at 1 [1])] }
/-- A `Thread.start` that cleans up only after a RuntimeError -/
theorem threadStart_wrong4 : Refuted (threadStart_only sW) (threadStart_w4 sW) :=
  bad (threadStart_only sW), (ob 4), { tape := [ok (ob 5), yes, ok (ob 0), ok (.at 1 [0]), ok (ob 2), ok (ob 2), ok (ob 4), ok (ob 2), ok (ob 2), err "ValueError" 2, err "ValueError" 0] }
/-- A `Thread.start` that does not have the step `_.is_set()`, as if it gave None, no or 0 -/
theorem threadStart_wrong5 : Refuted (threadStart_only sW) (threadStart (skip "_.is_set()" sW)) :=
  bad (threadStart_only sW), (ob 4), { tape := [ok (.at 1 [1]), ok (ob 4), ok (.at 1 [1])] }
/-- A `Thread.run` that does not call a target that is false -/
theorem threadRun_wrong1 : Refuted (threadRun_only sW) (threadRun_w1 sW) :=
  bad (threadRun_only sW), (ob 3), { tape := [ok (ob 2), err "OSError" 0, err "OSError" 1] }
/-- A `Thread.run` that loses the keywords -/
theorem threadRun_wrong2 : Refuted (threadRun_only sW) (threadRun_w2 sW) :=
  bad (threadRun_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 4), err "ValueError" 1] }
/-- A `Thread.run` that keeps the arguments alive -/
theorem threadRun_wrong3 : Refuted (threadRun_only sW) (threadRun_w3 sW) :=
  bad (threadRun_only sW), (ob 0), { tape := [ok (.at 0 []), ok (ob 5), err "ValueError" 1] }
/-- A `Thread.run` that does not have the step `del _._target`, as if it gave None, no or 0 -/
theorem threadRun_wrong4 : Refuted (threadRun_only sW) (threadRun (skip "del _._target" sW)) :=
  bad (threadRun_only sW), (ob 3), { tape := [ok (.at 0 []), err "OSError" 0] }
/-- A `Thread._bootstrap` that hides each exception of a daemon thread -/
theorem threadBootstrap_wrong1 : Refuted (threadBootstrap_only sW) (threadBootstrap_w1 sW) :=
  bad (threadBootstrap_only sW), (ob 2), { tape := [err "SystemExit" 1, ok (.at 1 [1]), ok (.at 0 [])] }
/-- A `Thread._bootstrap` that hides the exceptions of other threads at the end -/
theorem threadBootstrap_wrong2 : Refuted (threadBootstrap_only sW) (threadBootstrap_w2 sW) :=
  bad (threadBootstrap_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 1, err "SystemExit" 0] }
/-- A `Thread._bootstrap` that hides every exception -/
theorem threadBootstrap_wrong3 : Refuted (threadBootstrap_only sW) (threadBootstrap_w3 sW) :=
  bad (threadBootstrap_only sW), (ob 1), { tape := [err "ValueError" 1, ok (.at 1 [0])] }
/-- A `Thread._bootstrap` that does not have the step `_._bootstrap_inner()`, as if it gave None, no or 0 -/
theorem threadBootstrap_wrong4 : Refuted (threadBootstrap_only sW) (threadBootstrap (skip "_._bootstrap_inner()" sW)) :=
  bad (threadBootstrap_only sW), (ob 4), { tape := [ok (ob 1)] }
/-- A `Thread._set_ident` that takes the number of the system -/
theorem threadSetIdent_wrong1 : Refuted (threadSetIdent_only sW) (threadSetIdent_w1 sW) :=
  bad (threadSetIdent_only sW), (ob 1), { tape := [err "ValueError" 0] }
/-- A `Thread._set_ident` that sets the wrong field -/
theorem threadSetIdent_wrong2 : Refuted (threadSetIdent_only sW) (threadSetIdent_w2 sW) :=
  bad (threadSetIdent_only sW), (ob 1), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `Thread._set_ident` that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem threadSetIdent_wrong3 : Refuted (threadSetIdent_only sW) (threadSetIdent (skip "get_ident()" sW)) :=
  bad (threadSetIdent_only sW), (ob 1), { tape := [err "ValueError" 0] }
/-- A `Thread._set_native_id` that takes the ident -/
theorem threadSetNativeId_wrong1 : Refuted (threadSetNativeId_only sW) (threadSetNativeId_w1 sW) :=
  bad (threadSetNativeId_only sW), (ob 3), { tape := [err "ValueError" 0] }
/-- A `Thread._set_native_id` that sets the wrong field -/
theorem threadSetNativeId_wrong2 : Refuted (threadSetNativeId_only sW) (threadSetNativeId_w2 sW) :=
  bad (threadSetNativeId_only sW), (ob 2), { tape := [ok (ob 3), err "ValueError" 1] }
/-- A `Thread._set_native_id` that does not have the step `get_native_id()`, as if it gave None, no or 0 -/
theorem threadSetNativeId_wrong3 : Refuted (threadSetNativeId_only sW) (threadSetNativeId (skip "get_native_id()" sW)) :=
  bad (threadSetNativeId_only sW), (ob 3), { tape := [err "ValueError" 0] }
/-- A `Thread._set_os_name` that ignores another exception -/
theorem threadSetOsName_wrong1 : Refuted (threadSetOsName_only sW) (threadSetOsName_w1 sW) :=
  bad (threadSetOsName_only sW), (ob 0), { tape := [ok (ob 4), ok (tx "a"), err "OSError" 1] }
/-- A `Thread._set_os_name` that sets the empty name too -/
theorem threadSetOsName_wrong2 : Refuted (threadSetOsName_only sW) (threadSetOsName_w2 sW) :=
  bad (threadSetOsName_only sW), (ob 3), { tape := [ok (ob 2), err "OSError" 0] }
/-- A `Thread._set_os_name` that asks the property -/
theorem threadSetOsName_wrong3 : Refuted (threadSetOsName_only sW) (threadSetOsName_w3 sW) :=
  bad (threadSetOsName_only sW), (ob 0), { tape := [ok (ob 4), ok (tx "a"), err "OSError" 1] }
/-- A `Thread._set_os_name` that does not have the step `_set_name`, as if it gave None, no or 0 -/
theorem threadSetOsName_wrong4 : Refuted (threadSetOsName_only sW) (threadSetOsName (skip "_set_name" sW)) :=
  bad (threadSetOsName_only sW), (ob 4), { tape := [ok (.at 0 [])] }
/-- A `Thread._bootstrap_inner` that tells the starter after it is among the running threads -/
theorem threadBootstrapInner_wrong1 : Refuted (threadBootstrapInner_only sW) (threadBootstrapInner_w1 sW) :=
  bad (threadBootstrapInner_only sW), (ob 2), { tape := [ok (ob 4), ok (.at 1 [0]), ok (ob 2), err "KeyboardInterrupt" 2, ok (ob 4)] }
/-- A `Thread._bootstrap_inner` that hides the exception of run -/
theorem threadBootstrapInner_wrong2 : Refuted (threadBootstrapInner_only sW) (threadBootstrapInner_w2 sW) :=
  bad (threadBootstrapInner_only sW), (ob 0), { tape := [ok (ob 3), ok (.at 1 [0]), ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 1), ok (.at 0 []), ok (.at 0 []), err "ValueError" 1, ok (ob 2), ok (ob 4)] }
/-- A `Thread._bootstrap_inner` that runs without the context -/
theorem threadBootstrapInner_wrong3 : Refuted (threadBootstrapInner_only sW) (threadBootstrapInner_w3 sW) :=
  bad (threadBootstrapInner_only sW), (ob 0), { tape := [ok (ob 2), ok (.at 1 [0]), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 2), ok (.at 0 []), ok (.at 0 []), ok (ob 2), ok (ob 1), ok (ob 2), ok (ob 2)] }
/-- A `Thread._bootstrap_inner` that stays among the running threads -/
theorem threadBootstrapInner_wrong4 : Refuted (threadBootstrapInner_only sW) (threadBootstrapInner_w4 sW) :=
  bad (threadBootstrapInner_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 2, ok (ob 2)] }
/-- A `Thread._bootstrap_inner` that stays in `_limbo` -/
theorem threadBootstrapInner_wrong5 : Refuted (threadBootstrapInner_only sW) (threadBootstrapInner_w5 sW) :=
  bad (threadBootstrapInner_only sW), (ob 4), { tape := [ok (ob 5), ok (.at 1 [0]), ok (ob 3), ok (ob 4), ok (ob 1), ok (ob 1), ok (ob 0), ok (ob 3), ok (ob 3), err "OSError" 0, err "KeyboardInterrupt" 0, ok (ob 4)] }
end PyLean.CoreLibs.ThreadMod
