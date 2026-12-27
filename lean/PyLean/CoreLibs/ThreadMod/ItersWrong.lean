import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.ItersSpec
import PyLean.CoreLibs.ThreadMod.ItersWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `serialize_iterator.__init__` that does not ask for the iterator -/
theorem serialInit_wrong1 : Refuted (serialInit_only sW) (serialInit_w1 sW) :=
  bad (serialInit_only sW), ((ob 2), (ob 5)), { tape := [err "OSError" 2] }
/-- A `serialize_iterator.__init__` that has a lock that one thread can take twice -/
theorem serialInit_wrong2 : Refuted (serialInit_only sW) (serialInit_w2 sW) :=
  bad (serialInit_only sW), ((ob 4), (ob 1)), { tape := [ok (ob 0), ok (ob 2), err "KeyboardInterrupt" 2] }
/-- A `serialize_iterator.__init__` that does not have the step `Lock()`, as if it gave None, no or 0 -/
theorem serialInit_wrong3 : Refuted (serialInit_only sW) (serialInit (skip "Lock()" sW)) :=
  bad (serialInit_only sW), ((ob 4), (ob 1)), { tape := [ok (ob 0), ok (ob 2), err "KeyboardInterrupt" 2] }
/-- A `serialize_iterator.__iter__` that gives the iterator without the lock -/
theorem serialIter_wrong1 : Refuted (serialIter_only sW) (serialIter_w1 sW) :=
  bad (serialIter_only sW), (ob 1), { tape := [] }
/-- A `serialize_iterator.__iter__` that gives a new one -/
theorem serialIter_wrong2 : Refuted (serialIter_only sW) (serialIter_w2 sW) :=
  bad (serialIter_only sW), (ob 1), { tape := [] }
/-- A `serialize_iterator.__next__` that does not take the lock -/
theorem serialNext_wrong1 : Refuted (serialNext_only sW) (serialNext_w1 sW) :=
  bad (serialNext_only sW), (ob 3), { tape := [err "OSError" 2] }
/-- A `serialize_iterator.__next__` that loses the item -/
theorem serialNext_wrong2 : Refuted (serialNext_only sW) (serialNext_w2 sW) :=
  bad (serialNext_only sW), (ob 2), { tape := [ok (ob 5), ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 3)] }
/-- A `serialize_iterator.__next__` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem serialNext_wrong3 : Refuted (serialNext_only sW) (serialNext (skip "_.__enter__()" sW)) :=
  bad (serialNext_only sW), (ob 5), { tape := [ok (ob 5), err "KeyboardInterrupt" 2] }
/-- A `serialize_iterator.send` that does not take the lock -/
theorem serialSend_wrong1 : Refuted (serialSend_only sW) (serialSend_w1 sW) :=
  bad (serialSend_only sW), ((ob 4), (ob 5)), { tape := [err "ValueError" 1] }
/-- A `serialize_iterator.send` that loses the value -/
theorem serialSend_wrong2 : Refuted (serialSend_only sW) (serialSend_w2 sW) :=
  bad (serialSend_only sW), ((ob 1), (ob 4)), { tape := [ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 1)] }
/-- A `serialize_iterator.send` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem serialSend_wrong3 : Refuted (serialSend_only sW) (serialSend (skip "_.__enter__()" sW)) :=
  bad (serialSend_only sW), ((ob 3), (ob 5)), { tape := [ok (ob 1), err "OSError" 2] }
/-- A `serialize_iterator.throw` that does not take the lock -/
theorem serialThrow_wrong1 : Refuted (serialThrow_only sW) (serialThrow_w1 sW) :=
  bad (serialThrow_only sW), ((ob 4), (tupV [])), { tape := [err "ValueError" 2] }
/-- A `serialize_iterator.throw` that gives the arguments as one -/
theorem serialThrow_wrong2 : Refuted (serialThrow_only sW) (serialThrow_w2 sW) :=
  bad (serialThrow_only sW), ((ob 3), (tupV [])), { tape := [ok (ob 5), ok (ob 4), ok (ob 1), ok (ob 2), ok (ob 4)] }
/-- A `serialize_iterator.throw` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem serialThrow_wrong3 : Refuted (serialThrow_only sW) (serialThrow (skip "_.__enter__()" sW)) :=
  bad (serialThrow_only sW), ((ob 5), (tupV [])), { tape := [ok (ob 2), err "KeyboardInterrupt" 1] }
/-- A `serialize_iterator.close` that does not take the lock -/
theorem serialClose_wrong1 : Refuted (serialClose_only sW) (serialClose_w1 sW) :=
  bad (serialClose_only sW), (ob 1), { tape := [err "OSError" 2] }
/-- A `serialize_iterator.close` that loses the answer -/
theorem serialClose_wrong2 : Refuted (serialClose_only sW) (serialClose_w2 sW) :=
  bad (serialClose_only sW), (ob 5), { tape := [ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 1)] }
/-- A `serialize_iterator.close` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem serialClose_wrong3 : Refuted (serialClose_only sW) (serialClose (skip "_.__enter__()" sW)) :=
  bad (serialClose_only sW), (ob 2), { tape := [ok (ob 3), err "KeyboardInterrupt" 2] }
/-- A `synchronized_iterator` that gives the function without the name of the first -/
theorem synchronizedIterator_wrong1 : Refuted (synchronizedIterator_only sW) (synchronizedIterator_w1 sW) :=
  bad (synchronizedIterator_only sW), (ob 2), { tape := [ok (ob 0), err "ValueError" 2] }
/-- A `synchronized_iterator` that gives the function itself -/
theorem synchronizedIterator_wrong2 : Refuted (synchronizedIterator_only sW) (synchronizedIterator_w2 sW) :=
  bad (synchronizedIterator_only sW), (ob 5), { tape := [ok (ob 2), ok (ob 3), ok (ob 1)] }
/-- A `synchronized_iterator` that does not have the step `_(_)`, as if it gave None, no or 0 -/
theorem synchronizedIterator_wrong3 : Refuted (synchronizedIterator_only sW) (synchronizedIterator (skip "_(_)" sW)) :=
  bad (synchronizedIterator_only sW), (ob 2), { tape := [ok (ob 0), err "ValueError" 2] }
/-- A `synchronized_iterator.inner` that gives the iterator without a lock -/
theorem synchronizedIteratorInner_wrong1 : Refuted (synchronizedIteratorInner_only sW) (synchronizedIteratorInner_w1 sW) :=
  bad (synchronizedIteratorInner_only sW), ((ob 5), (tupV []), (ob 3)), { tape := [ok (ob 1), ok (ob 1)] }
/-- A `synchronized_iterator.inner` that loses the keywords -/
theorem synchronizedIteratorInner_wrong2 : Refuted (synchronizedIteratorInner_only sW) (synchronizedIteratorInner_w2 sW) :=
  bad (synchronizedIteratorInner_only sW), ((ob 5), (tupV [(ob 0)]), (ob 2)), { tape := [err "OSError" 0] }
/-- A `synchronized_iterator.inner` that does not have the step `_(*_, **_)`, as if it gave None, no or 0 -/
theorem synchronizedIteratorInner_wrong3 : Refuted (synchronizedIteratorInner_only sW) (synchronizedIteratorInner (skip "_(*_, **_)" sW)) :=
  bad (synchronizedIteratorInner_only sW), ((ob 5), (tupV [(ob 0)]), (ob 2)), { tape := [err "OSError" 0] }
/-- A `concurrent_tee` that gives the same object several times -/
theorem concurrentTee_wrong1 : Refuted (concurrentTee_only sW 9) (concurrentTee_w1 sW 9) :=
  bad (concurrentTee_only sW 9), ((ob 4), (some (.int 1))), { tape := [ok (ob 2), ok (ob 0), ok (ob 3), item (ob 5), err "OSError" 0] }
/-- A `concurrent_tee` that asks the iterable for several iterators -/
theorem concurrentTee_wrong2 : Refuted (concurrentTee_only sW 9) (concurrentTee_w2 sW 9) :=
  bad (concurrentTee_only sW 9), ((ob 4), (some (.int 1))), { tape := [ok (ob 2), ok (ob 0), ok (ob 3), item (ob 5), err "OSError" 0] }
/-- A `concurrent_tee` that gives one too many -/
theorem concurrentTee_wrong3 : Refuted (concurrentTee_only sW 9) (concurrentTee_w3 sW 9) :=
  bad (concurrentTee_only sW 9), ((ob 3), (some (.int 2))), { tape := [ok (ob 1), err "KeyboardInterrupt" 2] }
/-- A `concurrent_tee` that refuses 0 -/
theorem concurrentTee_wrong4 : Refuted (concurrentTee_only sW 9) (concurrentTee_w4 sW 9) :=
  bad (concurrentTee_only sW 9), ((ob 3), (some (ob 2))), { tape := [yes] }
/-- A `concurrent_tee` that does not have the step `_concurrent_tee(_)`, as if it gave None, no or 0 -/
theorem concurrentTee_wrong5 : Refuted (concurrentTee_only sW 9) (concurrentTee (skip "_concurrent_tee(_)" sW) 9) :=
  bad (concurrentTee_only sW 9), ((ob 3), none), { tape := [err "ValueError" 2] }
/-- A `_concurrent_tee.__init__` that has a lock of its own for the shared iterator -/
theorem teeInit_wrong1 : Refuted (teeInit_only sW) (teeInit_w1 sW) :=
  bad (teeInit_only sW), ((ob 5), (ob 2)), { tape := [yes, ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 4), err "OSError" 2] }
/-- A `_concurrent_tee.__init__` that does not see the items that the others have got -/
theorem teeInit_wrong2 : Refuted (teeInit_only sW) (teeInit_w2 sW) :=
  bad (teeInit_only sW), ((ob 4), (ob 0)), { tape := [yes, ok (ob 3), ok (ob 1), err "ValueError" 1] }
/-- A `_concurrent_tee.__init__` that does not ask for the iterator -/
theorem teeInit_wrong3 : Refuted (teeInit_only sW) (teeInit_w3 sW) :=
  bad (teeInit_only sW), ((ob 3), (ob 0)), { tape := [no, err "ValueError" 0] }
/-- A `_concurrent_tee.__init__` that does not have the step `isinstance(_, _concurrent_tee)`, as if it gave None, no or 0 -/
theorem teeInit_wrong4 : Refuted (teeInit_only sW) (teeInit (skip "isinstance(_, _concurrent_tee)" sW)) :=
  bad (teeInit_only sW), ((ob 4), (ob 5)), { tape := [err "KeyboardInterrupt" 2] }
/-- A `_concurrent_tee.__iter__` that gives the shared iterator -/
theorem teeIter_wrong1 : Refuted (teeIter_only sW) (teeIter_w1 sW) :=
  bad (teeIter_only sW), (ob 1), { tape := [] }
/-- A `_concurrent_tee.__iter__` that gives a new one -/
theorem teeIter_wrong2 : Refuted (teeIter_only sW) (teeIter_w2 sW) :=
  bad (teeIter_only sW), (ob 1), { tape := [] }
/-- A `_concurrent_tee.__next__` that does not ask again when it has the lock, so that an item is lost -/
theorem teeNext_wrong1 : Refuted (teeNext_only sW) (teeNext_w1 sW) :=
  bad (teeNext_only sW), (ob 3), { tape := [ok (ob 2), ok (.at 0 []), ok (ob 1), ok (ob 0), ok (ob 4), err "OSError" 2] }
/-- A `_concurrent_tee.__next__` that opens the link before the item is there -/
theorem teeNext_wrong2 : Refuted (teeNext_only sW) (teeNext_w2 sW) :=
  bad (teeNext_only sW), (ob 3), { tape := [ok (tupV [(ob 1), (.at 0 [])]), ok (ob 0), ok (ob 3), ok (ob 1), err "OSError" 0, err "OSError" 0] }
/-- A `_concurrent_tee.__next__` that gives the same item again -/
theorem teeNext_wrong3 : Refuted (teeNext_only sW) (teeNext_w3 sW) :=
  bad (teeNext_only sW), (ob 1), { tape := [ok (tupV [(ob 3), (ob 2)]), ok (ob 1)] }
/-- A `_concurrent_tee.__next__` that does not have the step `_[_]`, as if it gave None, no or 0 -/
theorem teeNext_wrong4 : Refuted (teeNext_only sW) (teeNext (skip "_[_]" sW)) :=
  bad (teeNext_only sW), (ob 0), { tape := [ok (ob 4), err "KeyboardInterrupt" 2] }
end PyLean.CoreLibs.ThreadMod
