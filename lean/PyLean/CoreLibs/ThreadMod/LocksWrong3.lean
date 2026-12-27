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

/-- A `Condition.wait_for` that waits for the whole timeout each time -/
theorem conditionWaitFor_wrong1 : Refuted (conditionWaitFor_only sW 9) (conditionWaitFor_w1 sW 9) :=
  bad (conditionWaitFor_only sW 9), ((ob 2), (ob 2), (some (.int 0))), { tape := [ok (.at 1 [0]), ok (ob 0), ok (.int 2), ok (ob 4), ok (.at 1 [0]), ok (ob 3), err "OSError" 2] }
/-- A `Condition.wait_for` that always says True -/
theorem conditionWaitFor_wrong2 : Refuted (conditionWaitFor_only sW 9) (conditionWaitFor_w2 sW 9) :=
  bad (conditionWaitFor_only sW 9), ((ob 1), (ob 0), (some (.int 5))), { tape := [ok (ob 1), yes] }
/-- A `Condition.wait_for` that waits once more with a timeout of 0 -/
theorem conditionWaitFor_wrong3 : Refuted (conditionWaitFor_only sW 9) (conditionWaitFor_w3 sW 9) :=
  bad (conditionWaitFor_only sW 9), ((ob 1), (ob 1), (some (.int 0))), { tape := [ok (.at 1 [0]), ok (ob 0), ok (.int 2), ok (ob 1), ok (.at 1 [0]), ok (ob 3), ok (ob 0), no, err "ValueError" 1] }
/-- A `Condition.wait_for` that waits before it asks for the first time -/
theorem conditionWaitFor_wrong4 : Refuted (conditionWaitFor_only sW 9) (conditionWaitFor_w4 sW 9) :=
  bad (conditionWaitFor_only sW 9), ((ob 1), (ob 3), (some (.int 0))), { tape := [err "OSError" 1] }
/-- A `Condition.wait_for` that does not have the step `_()`, as if it gave None, no or 0 -/
theorem conditionWaitFor_wrong5 : Refuted (conditionWaitFor_only sW 9) (conditionWaitFor (skip "_()" sW) 9) :=
  bad (conditionWaitFor_only sW 9), ((ob 5), (ob 0), (some (.int 0))), { tape := [ok (.at 1 [1])] }
/-- A `Condition.notify` that wakes all -/
theorem conditionNotify_wrong1 : Refuted (conditionNotify_only sW 9) (conditionNotify_w1 sW 9) :=
  bad (conditionNotify_only sW 9), ((ob 2), (some (.int 0))), { tape := [ok (.at 1 [1]), ok (ob 0), yes] }
/-- A `Condition.notify` that wakes the last one -/
theorem conditionNotify_wrong2 : Refuted (conditionNotify_only sW 9) (conditionNotify_w2 sW 9) :=
  bad (conditionNotify_only sW 9), ((ob 3), (some (.int 2))), { tape := [ok (.at 1 [1]), ok (ob 4), yes, err "RuntimeError" 1] }
/-- A `Condition.notify` that does not count -/
theorem conditionNotify_wrong3 : Refuted (conditionNotify_only sW 9) (conditionNotify_w3 sW 9) :=
  bad (conditionNotify_only sW 9), ((ob 3), (some (.int 1))), { tape := [ok (.at 1 [1]), ok (ob 1), yes, ok (ob 3), ok (ob 4), ok (ob 2), yes] }
/-- A `Condition.notify` that counts a waiter that is awake already -/
theorem conditionNotify_wrong4 : Refuted (conditionNotify_only sW 9) (conditionNotify_w4 sW 9) :=
  bad (conditionNotify_only sW 9), ((ob 5), (some (.int 1))), { tape := [ok (.at 1 [1]), ok (ob 4), yes, ok (ob 0), err "RuntimeError" 0, ok (ob 1), yes, ok (ob 0), err "ValueError" 0] }
/-- A `Condition.notify` that does not have the step `_._is_owned()`, as if it gave None, no or 0 -/
theorem conditionNotify_wrong5 : Refuted (conditionNotify_only sW 9) (conditionNotify (skip "_._is_owned()" sW) 9) :=
  bad (conditionNotify_only sW 9), ((ob 3), (some (.int 2))), { tape := [err "RuntimeError" 1] }
/-- A `Condition.notify_all` that wakes one -/
theorem conditionNotifyAll_wrong1 : Refuted (conditionNotifyAll_only sW) (conditionNotifyAll_w1 sW) :=
  bad (conditionNotifyAll_only sW), (ob 4), { tape := [err "KeyboardInterrupt" 1] }
/-- A `Condition.notify_all` that leaves one asleep -/
theorem conditionNotifyAll_wrong2 : Refuted (conditionNotifyAll_only sW) (conditionNotifyAll_w2 sW) :=
  bad (conditionNotifyAll_only sW), (ob 1), { tape := [ok (ob 4), is 2, ok (ob 3)] }
/-- A `Condition.notify_all` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem conditionNotifyAll_wrong3 : Refuted (conditionNotifyAll_only sW) (conditionNotifyAll (skip "len(_)" sW)) :=
  bad (conditionNotifyAll_only sW), (ob 5), { tape := [ok (ob 2), err "OSError" 1] }
/-- A `Condition.notifyAll` that wakes one -/
theorem conditionNotifyAllOld_wrong1 : Refuted (conditionNotifyAllOld_only sW) (conditionNotifyAllOld_w1 sW) :=
  bad (conditionNotifyAllOld_only sW), (ob 4), { tape := [ok (ob 0), ok (ob 1), ok (ob 1)] }
/-- A `Condition.notifyAll` that warns of its own line -/
theorem conditionNotifyAllOld_wrong2 : Refuted (conditionNotifyAllOld_only sW) (conditionNotifyAllOld_w2 sW) :=
  bad (conditionNotifyAllOld_only sW), (ob 5), { tape := [ok (ob 1), err "OSError" 0] }
/-- A `Condition.notifyAll` that does not have the step `import warnings`, as if it gave None, no or 0 -/
theorem conditionNotifyAllOld_wrong3 : Refuted (conditionNotifyAllOld_only sW) (conditionNotifyAllOld (skip "import warnings" sW)) :=
  bad (conditionNotifyAllOld_only sW), (ob 5), { tape := [err "OSError" 2] }
end PyLean.CoreLibs.ThreadMod
