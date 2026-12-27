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

/-- A `Thread._bootstrap_inner` that does not have the step `_._set_ident()`, as if it gave None, no or 0 -/
theorem threadBootstrapInner_wrong6 : Refuted (threadBootstrapInner_only sW) (threadBootstrapInner (skip "_._set_ident()" sW)) :=
  bad (threadBootstrapInner_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 2, ok (ob 2)] }
/-- A `Thread._delete` that takes its own ident and not that of the thread that runs -/
theorem threadDelete_wrong1 : Refuted (threadDelete_only sW) (threadDelete_w1 sW) :=
  bad (threadDelete_only sW), (ob 1), { tape := [ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 0)] }
/-- A `Thread._delete` that does not take the lock -/
theorem threadDelete_wrong2 : Refuted (threadDelete_only sW) (threadDelete_w2 sW) :=
  bad (threadDelete_only sW), (ob 2), { tape := [err "OSError" 1] }
/-- A `Thread._delete` that does not have the step `_active_limbo_lock`, as if it gave None, no or 0 -/
theorem threadDelete_wrong3 : Refuted (threadDelete_only sW) (threadDelete (skip "_active_limbo_lock" sW)) :=
  bad (threadDelete_only sW), (ob 2), { tape := [err "OSError" 1] }
/-- A `Thread.join` that waits for ever with a timeout below 0 -/
theorem threadJoin_wrong1 : Refuted (threadJoin_only sW) (threadJoin_w1 sW) :=
  bad (threadJoin_only sW), ((ob 1), (some (ob 2))), { tape := [ok (.at 1 [1]), ok (ob 1), ok (.at 1 [1]), ok (ob 4), err "OSError" 1] }
/-- A `Thread.join` that waits without the timeout -/
theorem threadJoin_wrong2 : Refuted (threadJoin_only sW) (threadJoin_w2 sW) :=
  bad (threadJoin_only sW), ((ob 1), (some (.int 0))), { tape := [ok (.at 1 [1]), ok (ob 2), ok (.at 1 [1]), ok (ob 2), ok (ob 1), ok (ob 2), ok (ob 1)] }
/-- A `Thread.join` that does nothing for itself -/
theorem threadJoin_wrong3 : Refuted (threadJoin_only sW) (threadJoin_w3 sW) :=
  bad (threadJoin_only sW), ((ob 1), (some (.int 0))), { tape := [ok (.at 1 [1]), ok (ob 1), ok (.at 1 [1]), ok (ob 1)] }
/-- A `Thread.join` that gives what the handle gives -/
theorem threadJoin_wrong4 : Refuted (threadJoin_only sW) (threadJoin_w4 sW) :=
  bad (threadJoin_only sW), ((ob 5), (some (.at 0 []))), { tape := [ok (.at 1 [1]), ok (ob 2), ok (.at 1 [1]), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- A `Thread.join` that does not have the step `_.is_set()`, as if it gave None, no or 0 -/
theorem threadJoin_wrong5 : Refuted (threadJoin_only sW) (threadJoin (skip "_.is_set()" sW)) :=
  bad (threadJoin_only sW), ((ob 2), (some (.int 0))), { tape := [ok (.at 1 [1]), ok (ob 5), ok (.at 1 [0])] }
/-- A `Thread.name` that answers before `Thread.__init__` was called -/
theorem threadName_wrong1 : Refuted (threadName_only sW) (threadName_w1 sW) :=
  bad (threadName_only sW), (ob 4), { tape := [ok (.at 1 [0])] }
/-- A `Thread.name` that gives the ident -/
theorem threadName_wrong2 : Refuted (threadName_only sW) (threadName_w2 sW) :=
  bad (threadName_only sW), (ob 3), { tape := [ok (.at 1 [1]), ok (tx "")] }
/-- A `Thread.name` that asks for another attribute than `_name` -/
theorem threadName_wrong3 : Refuted (threadName_only sW) (threadName (swap "_name" "other" sW)) :=
  bad (threadName_only sW), (ob 3), { tape := [ok (.at 1 [1]), ok (tx "")] }
/-- A `Thread.name` (set) that keeps an object that is no text -/
theorem threadNameSet_wrong1 : Refuted (threadNameSet_only sW) (threadNameSet_w1 sW) :=
  bad (threadNameSet_only sW), ((ob 2), (ob 2)), { tape := [ok (.at 1 [1]), err "KeyboardInterrupt" 2] }
/-- A `Thread.name` (set) that does not tell the system -/
theorem threadNameSet_wrong2 : Refuted (threadNameSet_only sW) (threadNameSet_w2 sW) :=
  bad (threadNameSet_only sW), ((ob 4), (ob 2)), { tape := [ok (.at 1 [1]), { t := cs "b/c" }, ok (ob 2), ok (ob 5), ok (.at 0 []), yes, ok (ob 4)] }
/-- A `Thread.name` (set) that gives the running thread the name of another -/
theorem threadNameSet_wrong3 : Refuted (threadNameSet_only sW) (threadNameSet_w3 sW) :=
  bad (threadNameSet_only sW), ((ob 2), (ob 4)), { tape := [ok (.at 1 [1]), { t := cs "a" }, ok (ob 5), err "OSError" 0] }
/-- A `Thread.name` (set) that does not have the step `get_ident()`, as if it gave None, no or 0 -/
theorem threadNameSet_wrong4 : Refuted (threadNameSet_only sW) (threadNameSet (skip "get_ident()" sW)) :=
  bad (threadNameSet_only sW), ((ob 2), (ob 4)), { tape := [ok (.at 1 [1]), { t := cs "a" }, ok (ob 5), err "OSError" 0] }
/-- A `Thread.ident` that answers before `Thread.__init__` was called -/
theorem threadIdent_wrong1 : Refuted (threadIdent_only sW) (threadIdent_w1 sW) :=
  bad (threadIdent_only sW), (ob 0), { tape := [ok (.at 1 [0])] }
/-- A `Thread.ident` that gives the number of the system -/
theorem threadIdent_wrong2 : Refuted (threadIdent_only sW) (threadIdent_w2 sW) :=
  bad (threadIdent_only sW), (ob 5), { tape := [ok (.at 1 [1]), ok (ob 1)] }
/-- A `Thread.ident` that asks for another attribute than `_ident` -/
theorem threadIdent_wrong3 : Refuted (threadIdent_only sW) (threadIdent (swap "_ident" "other" sW)) :=
  bad (threadIdent_only sW), (ob 5), { tape := [ok (.at 1 [1]), ok (ob 1)] }
/-- A `Thread.native_id` that answers before `Thread.__init__` was called -/
theorem threadNativeId_wrong1 : Refuted (threadNativeId_only sW) (threadNativeId_w1 sW) :=
  bad (threadNativeId_only sW), (ob 1), { tape := [err "KeyboardInterrupt" 0] }
/-- A `Thread.native_id` that gives the ident -/
theorem threadNativeId_wrong2 : Refuted (threadNativeId_only sW) (threadNativeId_w2 sW) :=
  bad (threadNativeId_only sW), (ob 5), { tape := [ok (.at 1 [1]), ok (ob 4)] }
/-- A `Thread.native_id` that asks for another attribute than `_native_id` -/
theorem threadNativeId_wrong3 : Refuted (threadNativeId_only sW) (threadNativeId (swap "_native_id" "other" sW)) :=
  bad (threadNativeId_only sW), (ob 5), { tape := [ok (.at 1 [1]), ok (ob 4)] }
/-- A `Thread.is_alive` that says True before the start -/
theorem threadIsAlive_wrong1 : Refuted (threadIsAlive_only sW) (threadIsAlive_w1 sW) :=
  bad (threadIsAlive_only sW), (ob 4), { tape := [ok (.at 1 [1]), err "ValueError" 0] }
/-- A `Thread.is_alive` that says the opposite -/
theorem threadIsAlive_wrong2 : Refuted (threadIsAlive_only sW) (threadIsAlive_w2 sW) :=
  bad (threadIsAlive_only sW), (ob 0), { tape := [ok (.at 1 [1]), ok (ob 0), ok (.at 1 [1]), ok (ob 2), ok (.at 1 [1])] }
/-- A `Thread.is_alive` that answers before `Thread.__init__` was called -/
theorem threadIsAlive_wrong3 : Refuted (threadIsAlive_only sW) (threadIsAlive_w3 sW) :=
  bad (threadIsAlive_only sW), (ob 2), { tape := [ok (.at 1 [0])] }
/-- A `Thread.is_alive` that does not have the step `_.is_set()`, as if it gave None, no or 0 -/
theorem threadIsAlive_wrong4 : Refuted (threadIsAlive_only sW) (threadIsAlive (skip "_.is_set()" sW)) :=
  bad (threadIsAlive_only sW), (ob 2), { tape := [ok (.at 1 [1]), ok (ob 1), err "OSError" 0] }
/-- A `Thread.daemon` that answers before `Thread.__init__` was called -/
theorem threadDaemon_wrong1 : Refuted (threadDaemon_only sW) (threadDaemon_w1 sW) :=
  bad (threadDaemon_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 1] }
/-- A `Thread.daemon` that gives a bool -/
theorem threadDaemon_wrong2 : Refuted (threadDaemon_only sW) (threadDaemon_w2 sW) :=
  bad (threadDaemon_only sW), (ob 0), { tape := [ok (.at 1 [1]), ok (ob 0)] }
/-- A `Thread.daemon` that asks for another attribute than `_daemonic` -/
theorem threadDaemon_wrong3 : Refuted (threadDaemon_only sW) (threadDaemon (swap "_daemonic" "other" sW)) :=
  bad (threadDaemon_only sW), (ob 2), { tape := [ok (.at 1 [1]), ok (.at 1 [1])] }
/-- A `Thread.daemon` (set) that changes a thread that runs -/
theorem threadDaemonSet_wrong1 : Refuted (threadDaemonSet_only sW) (threadDaemonSet_w1 sW) :=
  bad (threadDaemonSet_only sW), ((ob 1), (.at 1 [0])), { tape := [ok (.at 1 [1]), err "OSError" 2] }
/-- A `Thread.daemon` (set) that refuses False too where daemon threads are not allowed -/
theorem threadDaemonSet_wrong2 : Refuted (threadDaemonSet_only sW) (threadDaemonSet_w2 sW) :=
  bad (threadDaemonSet_only sW), ((ob 1), (.at 1 [0])), { tape := [ok (.at 1 [1]), err "OSError" 2] }
/-- A `Thread.daemon` (set) that keeps a bool -/
theorem threadDaemonSet_wrong3 : Refuted (threadDaemonSet_only sW) (threadDaemonSet_w3 sW) :=
  bad (threadDaemonSet_only sW), ((ob 4), (ob 2)), { tape := [ok (.at 1 [1]), no, ok (ob 1), ok (.at 1 [0]), ok (ob 1)] }
/-- A `Thread.daemon` (set) that does not have the step `_.is_set()`, as if it gave None, no or 0 -/
theorem threadDaemonSet_wrong4 : Refuted (threadDaemonSet_only sW) (threadDaemonSet (skip "_.is_set()" sW)) :=
  bad (threadDaemonSet_only sW), ((ob 0), (.at 1 [0])), { tape := [ok (.at 1 [1]), ok (ob 0), ok (.at 1 [1])] }
/-- A `Thread.isDaemon` that does not ask the property -/
theorem threadIsDaemon_wrong1 : Refuted (threadIsDaemon_only sW) (threadIsDaemon_w1 sW) :=
  bad (threadIsDaemon_only sW), (ob 5), { tape := [ok (ob 4), ok (ob 1), err "ValueError" 0] }
/-- A `Thread.isDaemon` that gives None -/
theorem threadIsDaemon_wrong2 : Refuted (threadIsDaemon_only sW) (threadIsDaemon_w2 sW) :=
  bad (threadIsDaemon_only sW), (ob 3), { tape := [ok (ob 0), ok (ob 4), ok (.at 1 [0])] }
/-- A `Thread.isDaemon` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem threadIsDaemon_wrong3 : Refuted (threadIsDaemon_only sW) (threadIsDaemon (skip "import warnings" sW)) :=
  bad (threadIsDaemon_only sW), (ob 1), { tape := [err "ValueError" 1] }
/-- A `Thread.setDaemon` that goes past the checks of the property -/
theorem threadSetDaemon_wrong1 : Refuted (threadSetDaemon_only sW) (threadSetDaemon_w1 sW) :=
  bad (threadSetDaemon_only sW), ((ob 0), (ob 5)), { tape := [ok (ob 4), ok (ob 2), err "OSError" 0] }
/-- A `Thread.setDaemon` that always sets True -/
theorem threadSetDaemon_wrong2 : Refuted (threadSetDaemon_only sW) (threadSetDaemon_w2 sW) :=
  bad (threadSetDaemon_only sW), ((ob 0), (ob 5)), { tape := [ok (ob 4), ok (ob 2), err "OSError" 0] }
/-- A `Thread.setDaemon` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem threadSetDaemon_wrong3 : Refuted (threadSetDaemon_only sW) (threadSetDaemon (skip "import warnings" sW)) :=
  bad (threadSetDaemon_only sW), ((ob 2), (ob 2)), { tape := [err "ValueError" 2] }
/-- A `Thread.getName` that does not ask the property -/
theorem threadGetName_wrong1 : Refuted (threadGetName_only sW) (threadGetName_w1 sW) :=
  bad (threadGetName_only sW), (ob 1), { tape := [ok (ob 0), ok (ob 0), ok (ob 0)] }
/-- A `Thread.getName` that gives None -/
theorem threadGetName_wrong2 : Refuted (threadGetName_only sW) (threadGetName_w2 sW) :=
  bad (threadGetName_only sW), (ob 1), { tape := [ok (ob 0), ok (ob 0), ok (ob 0)] }
/-- A `Thread.getName` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem threadGetName_wrong3 : Refuted (threadGetName_only sW) (threadGetName (skip "import warnings" sW)) :=
  bad (threadGetName_only sW), (ob 2), { tape := [err "OSError" 1] }
/-- A `Thread.setName` that goes past the property -/
theorem threadSetName_wrong1 : Refuted (threadSetName_only sW) (threadSetName_w1 sW) :=
  bad (threadSetName_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 3), ok (ob 1), ok (ob 4)] }
/-- A `Thread.setName` that makes a text of it first -/
theorem threadSetName_wrong2 : Refuted (threadSetName_only sW) (threadSetName_w2 sW) :=
  bad (threadSetName_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 3), ok (ob 1), ok (ob 4)] }
/-- A `Thread.setName` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem threadSetName_wrong3 : Refuted (threadSetName_only sW) (threadSetName (skip "import warnings" sW)) :=
  bad (threadSetName_only sW), ((ob 3), (ob 5)), { tape := [err "OSError" 2] }
end PyLean.CoreLibs.ThreadMod
