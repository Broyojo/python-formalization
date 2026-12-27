import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.FutureSpec
import PyLean.CoreLibs.FutMod.FutureWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `Future.set_result` that sets the result a second time -/
theorem futureSetResult_wrong1 : Refuted (futureSetResult_only sW 9) (futureSetResult_w1 sW 9) :=
  bad (futureSetResult_only sW 9), ((ob 4), (.at 0 [])), { tape := [ok (ob 3), ok (ob 1), ok (tx "FINISHED"), err "KeyboardInterrupt" 2, err "KeyboardInterrupt" 0] }
/-- A `Future.set_result` that does not call the callbacks -/
theorem futureSetResult_wrong2 : Refuted (futureSetResult_only sW 9) (futureSetResult_w2 sW 9) :=
  bad (futureSetResult_only sW 9), ((ob 5), (.at 0 [])), { tape := [ok (ob 1), ok (ob 2), ok (tx "FINISHED"), no, ok (ob 1), ok (ob 2), ok (ob 2), ok (ob 2), {}, ok (ob 1), ok (ob 3), ok (ob 1), ok (ob 2)] }
/-- A `Future.set_result` that says that it is finished before the result is there, which `_get_snapshot` reads without the lock -/
theorem futureSetResult_wrong3 : Refuted (futureSetResult_only sW 9) (futureSetResult_w3 sW 9) :=
  bad (futureSetResult_only sW 9), ((ob 0), (.at 0 [])), { tape := [ok (ob 5), ok (ob 4), ok (ob 2), no, err "ValueError" 0, ok (ob 1)] }
/-- A `Future.set_result` that tells the waiters of an exception -/
theorem futureSetResult_wrong4 : Refuted (futureSetResult_only sW 9) (futureSetResult_w4 sW 9) :=
  bad (futureSetResult_only sW 9), ((ob 5), (ob 5)), { tape := [ok (ob 3), ok (ob 5), ok (tx "CANCELLED"), no, ok (ob 4), ok (ob 1), ok (ob 3), ok (ob 1), item (ob 4), ok (ob 3), err "ValueError" 0, ok (ob 1)] }
/-- A `Future.set_result` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureSetResult_wrong5 : Refuted (futureSetResult_only sW 9) (futureSetResult (skip "_.__enter__()" sW) 9) :=
  bad (futureSetResult_only sW 9), ((ob 1), (.at 0 [])), { tape := [ok (ob 1), err "ValueError" 2] }
/-- A `Future.set_exception` that sets the exception a second time -/
theorem futureSetException_wrong1 : Refuted (futureSetException_only sW 9) (futureSetException_w1 sW 9) :=
  bad (futureSetException_only sW 9), ((ob 3), (.at 0 [])), { tape := [ok (ob 5), ok (ob 4), ok (tx "CANCELLED"), err "ValueError" 0, ok (ob 0)] }
/-- A `Future.set_exception` that does not call the callbacks -/
theorem futureSetException_wrong2 : Refuted (futureSetException_only sW 9) (futureSetException_w2 sW 9) :=
  bad (futureSetException_only sW 9), ((ob 1), (.at 0 [])), { tape := [ok (ob 0), ok (ob 1), ok (tx "PENDING"), no, ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 5), {}, ok (ob 2), ok (ob 4), ok (ob 4), ok (ob 3)] }
/-- A `Future.set_exception` that tells the waiters of a result -/
theorem futureSetException_wrong3 : Refuted (futureSetException_only sW 9) (futureSetException_w3 sW 9) :=
  bad (futureSetException_only sW 9), ((ob 0), (.at 0 [])), { tape := [ok (ob 0), ok (ob 2), ok (tx "FINISHED"), no, ok (ob 3), ok (ob 1), ok (ob 0), ok (ob 5), item (ob 0), err "OSError" 1, ok (ob 4)] }
/-- A `Future.set_exception` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureSetException_wrong4 : Refuted (futureSetException_only sW 9) (futureSetException (skip "_.__enter__()" sW) 9) :=
  bad (futureSetException_only sW 9), ((ob 0), (.at 0 [])), { tape := [ok (ob 3), err "KeyboardInterrupt" 2] }
/-- A `Future._get_snapshot` that says that a cancelled future is not done -/
theorem futureGetSnapshot_wrong1 : Refuted (futureGetSnapshot_only sW) (futureGetSnapshot_w1 sW) :=
  bad (futureGetSnapshot_only sW), (ob 5), { tape := [ok (tx "CANCELLED"), ok (ob 5), ok (ob 1), ok (tx "RUNNING"), ok (tx "PENDING"), yes, ok (ob 1)] }
/-- A `Future._get_snapshot` that gives the result of a future that is not done -/
theorem futureGetSnapshot_wrong2 : Refuted (futureGetSnapshot_only sW) (futureGetSnapshot_w2 sW) :=
  bad (futureGetSnapshot_only sW), (ob 2), { tape := [ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 0), ok (ob 0), ok (tx "CANCELLED"), ok (tx "FINISHED"), no, ok (ob 4)] }
/-- A `Future._get_snapshot` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureGetSnapshot_wrong3 : Refuted (futureGetSnapshot_only sW) (futureGetSnapshot (skip "_.__enter__()" sW)) :=
  bad (futureGetSnapshot_only sW), (ob 4), { tape := [ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 5), err "ValueError" 0] }
end PyLean.CoreLibs.FutMod
