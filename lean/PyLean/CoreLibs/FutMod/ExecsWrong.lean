import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.ExecsSpec
import PyLean.CoreLibs.FutMod.ExecsWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `as_completed` that never clears the event, so that it does not wait any more -/
theorem asCompleted_wrong1 : Refuted (asCompleted_only sW 9) (asCompleted_w1 sW 9) :=
  bad (asCompleted_only sW 9), ((ob 3), (some (.int (-1)))), { tape := [ok (ob 4), ok (.int 0), ok (ob 0), is 2, ok (ob 1), ok (ob 1), ok (ob 5), {}, ok (ob 4), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 1), yes, ok (ob 1), ok (ob 0), no, ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 0), err "ValueError" 1, ok (ob 0), err "KeyboardInterrupt" 0] }
/-- A `as_completed` that gives the futures in the other order -/
theorem asCompleted_wrong2 : Refuted (asCompleted_only sW 9) (asCompleted_w2 sW 9) :=
  bad (asCompleted_only sW 9), ((ob 3), (some (.at 0 []))), { tape := [ok (ob 1), is 5, ok (ob 4), ok (ob 3), ok (ob 4), {}, ok (ob 4), ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 2), yes, ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 3), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 0), err "GeneratorExit" 2, ok (ob 2), {}] }
/-- A `as_completed` that raises while there is time -/
theorem asCompleted_wrong3 : Refuted (asCompleted_only sW 9) (asCompleted_w3 sW 9) :=
  bad (asCompleted_only sW 9), ((ob 0), (some (.int 5))), { tape := [ok (ob 1), ok (.int 2), ok (ob 5), is 5, ok (ob 3), ok (ob 3), ok (ob 0), {}, ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 1), yes, ok (ob 1), ok (ob 3), no, ok (ob 3), err "GeneratorExit" 0, err "ValueError" 1] }
/-- A `as_completed` that gives a future twice that was given twice -/
theorem asCompleted_wrong4 : Refuted (asCompleted_only sW 9) (asCompleted_w4 sW 9) :=
  bad (asCompleted_only sW 9), ((ob 5), none), { tape := [err "OSError" 0] }
/-- A `as_completed` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem asCompleted_wrong5 : Refuted (asCompleted_only sW 9) (asCompleted (skip "_.__enter__()" sW) 9) :=
  bad (asCompleted_only sW 9), ((ob 4), (some (.int 5))), { tape := [ok (ob 1), ok (ob 2), ok (ob 5), is 2, ok (ob 3), err "OSError" 0] }
/-- A `wait` that forgets the futures that finished while it waited -/
theorem waitFor_wrong1 : Refuted (waitFor_only sW 9) (waitFor_w1 sW 9) :=
  bad (waitFor_only sW 9), ((ob 3), (some (.int 5)), none), { tape := [ok (ob 1), ok (ob 2), ok (ob 2), ok (ob 1), {}, ok (ob 4), ok (.int 0), is 1, is 0, ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 2), {}, ok (ob 3), ok (ob 5), ok (.int 1), ok (ob 1)] }
/-- A `wait` that does not pass the timeout on -/
theorem waitFor_wrong2 : Refuted (waitFor_only sW 9) (waitFor_w2 sW 9) :=
  bad (waitFor_only sW 9), ((ob 5), (some (ob 5)), (some (tx "no"))), { tape := [ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 5), item (ob 2), ok (tx "RUNNING"), {}, ok (ob 2), ok (ob 2), is 0, is 2, ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 5), err "ValueError" 2] }
/-- A `wait` that gives the futures that were not done at the beginning -/
theorem waitFor_wrong3 : Refuted (waitFor_only sW 9) (waitFor_w3 sW 9) :=
  bad (waitFor_only sW 9), ((ob 3), (some (.int 5)), none), { tape := [ok (ob 1), ok (ob 2), ok (ob 2), ok (ob 1), {}, ok (ob 4), ok (.int 0), is 1, is 0, ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 2), {}, ok (ob 3), ok (ob 5), ok (.int 1), ok (ob 1)] }
/-- A `wait` that comes back when one is done -/
theorem waitFor_wrong4 : Refuted (waitFor_only sW 9) (waitFor_w4 sW 9) :=
  bad (waitFor_only sW 9), ((ob 5), none, none), { tape := [ok (ob 5), ok (ob 5), ok (ob 4), ok (ob 2), {}, ok (ob 4), ok (.int 0), err "KeyboardInterrupt" 2, err "KeyboardInterrupt" 2] }
/-- A `wait` that does not have the step `set(_)`, as if it gave None, no or 0 -/
theorem waitFor_wrong5 : Refuted (waitFor_only sW 9) (waitFor (skip "set(_)" sW) 9) :=
  bad (waitFor_only sW 9), ((ob 4), (some (.int 0)), (some (.at 0 []))), { tape := [err "OSError" 1] }
/-- A `Executor.submit` that gives None -/
theorem executorSubmit_wrong1 : Refuted (executorSubmit_only sW) (executorSubmit_w1 sW) :=
  bad (executorSubmit_only sW), ((ob 1), (ob 4), (tupV []), (ob 4)), { tape := [] }
/-- A `Executor.map` that takes a buffersize of 0 -/
theorem executorMap_wrong1 : Refuted (executorMap_only sW 9) (executorMap_w1 sW 9) :=
  bad (executorMap_only sW 9), ((ob 2), (ob 2), (tupV []), (some (.int (-1))), (some (.int 0)), (some (ob 3))), { tape := [yes, yes] }
/-- A `Executor.map` that submits all at once in spite of the buffersize -/
theorem executorMap_wrong2 : Refuted (executorMap_only sW 9) (executorMap_w2 sW 9) :=
  bad (executorMap_only sW 9), ((ob 3), (ob 2), (tupV []), none, (some (.int 7)), (some (.int 1))), { tape := [yes, ok (ob 5), err "OSError" 1] }
/-- A `Executor.map` that keeps the executor alive -/
theorem executorMap_wrong3 : Refuted (executorMap_only sW 9) (executorMap_w3 sW 9) :=
  bad (executorMap_only sW 9), ((ob 0), (ob 4), (tupV []), none, (some (.int 1)), none), { tape := [ok (ob 0), ok (ob 4), {}, ok (ob 0), ok (ob 0)] }
/-- A `Executor.map` that does not have the step `_.submit(_, *_)`, as if it gave None, no or 0 -/
theorem executorMap_wrong4 : Refuted (executorMap_only sW 9) (executorMap (skip "_.submit(_, *_)" sW) 9) :=
  bad (executorMap_only sW 9), ((ob 5), (ob 4), (tupV []), (some (.int 5)), none, none), { tape := [ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 5), item (ob 5), ok (ob 5), err "KeyboardInterrupt" 1] }
/-- A `Executor.map.result_iterator` that takes the newest future first -/
theorem executorMapResultIterator_wrong1 : Refuted (executorMapResultIterator_only sW 9) (executorMapResultIterator_w1 sW 9) :=
  bad (executorMapResultIterator_only sW 9), ((ob 4), (.at 0 []), (.int 0), (ob 4), (ob 2), (ob 4), (ob 2)), { tape := [ok (ob 1), yes, err "KeyboardInterrupt" 2, err "GeneratorExit" 0] }
/-- A `Executor.map.result_iterator` that does not reverse the futures -/
theorem executorMapResultIterator_wrong2 : Refuted (executorMapResultIterator_only sW 9) (executorMapResultIterator_w2 sW 9) :=
  bad (executorMapResultIterator_only sW 9), ((ob 3), (.int 5), (.int 1), (.int 7), (ob 5), (ob 2), (ob 3)), { tape := [err "ValueError" 0, err "KeyboardInterrupt" 2] }
/-- A `Executor.map.result_iterator` that leaves the futures running when it is closed -/
theorem executorMapResultIterator_wrong3 : Refuted (executorMapResultIterator_only sW 9) (executorMapResultIterator_w3 sW 9) :=
  bad (executorMapResultIterator_only sW 9), ((ob 2), (.int 5), (.at 0 []), (.at 0 []), (ob 0), (ob 5), (ob 4)), { tape := [err "KeyboardInterrupt" 2, ok (ob 3), item (ob 5), err "ValueError" 1] }
/-- A `Executor.map.result_iterator` that gives the result of the newest item before those that are older -/
theorem executorMapResultIterator_wrong4 : Refuted (executorMapResultIterator_only sW 9) (executorMapResultIterator_w4 sW 9) :=
  bad (executorMapResultIterator_only sW 9), ((ob 0), (.at 0 []), (ob 2), (.at 0 []), (ob 3), (ob 1), (ob 1)), { tape := [ok (ob 3), yes, yes, ok (ob 1), yes, ok (tupV [(ob 1), (ob 3)]), ok (ob 0), ok (ob 2), err "GeneratorExit" 0, ok (ob 2), {}] }
/-- A `Executor.map.result_iterator` that does not have the step `_.pop()`, as if it gave None, no or 0 -/
theorem executorMapResultIterator_wrong5 : Refuted (executorMapResultIterator_only sW 9) (executorMapResultIterator (skip "_.pop()" sW) 9) :=
  bad (executorMapResultIterator_only sW 9), ((ob 4), (.at 0 []), (.int 0), (ob 4), (ob 2), (ob 4), (ob 2)), { tape := [ok (ob 1), yes, err "KeyboardInterrupt" 2, err "GeneratorExit" 0] }
/-- A `Executor.shutdown` that gives the executor -/
theorem executorShutdown_wrong1 : Refuted (executorShutdown_only sW) (executorShutdown_w1 sW) :=
  bad (executorShutdown_only sW), ((ob 2), (some (.at 1 [1])), none), { tape := [] }
/-- A `Executor.__enter__` that gives None -/
theorem executorEnter_wrong1 : Refuted (executorEnter_only sW) (executorEnter_w1 sW) :=
  bad (executorEnter_only sW), (ob 5), { tape := [] }
/-- A `Executor.__exit__` that does not wait -/
theorem executorExit_wrong1 : Refuted (executorExit_only sW) (executorExit_w1 sW) :=
  bad (executorExit_only sW), ((ob 1), (ob 4), (ob 2), (ob 3)), { tape := [ok (ob 5)] }
/-- A `Executor.__exit__` that drops the exception -/
theorem executorExit_wrong2 : Refuted (executorExit_only sW) (executorExit_w2 sW) :=
  bad (executorExit_only sW), ((ob 1), (ob 4), (ob 2), (ob 3)), { tape := [ok (ob 5)] }
/-- A `Executor.__exit__` that does not have the step `_.shutdown(wait=_)`, as if it gave None, no or 0 -/
theorem executorExit_wrong3 : Refuted (executorExit_only sW) (executorExit (skip "_.shutdown(wait=_)" sW)) :=
  bad (executorExit_only sW), ((ob 1), (ob 4), (ob 2), (ob 3)), { tape := [ok (ob 5)] }
end PyLean.CoreLibs.FutMod
