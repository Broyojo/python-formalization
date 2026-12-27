import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.SyncSpec
import PyLean.CoreLibs.ThreadMod.SyncWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `Barrier.abort` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem barrierAbort_wrong3 : Refuted (barrierAbort_only sW) (barrierAbort (skip "_.__enter__()" sW)) :=
  bad (barrierAbort_only sW), (ob 4), { tape := [ok (ob 1), err "KeyboardInterrupt" 0] }
/-- A `Barrier._break` that takes the barrier for one that is being reset -/
theorem barrierBreak_wrong1 : Refuted (barrierBreak_only sW) (barrierBreak_w1 sW) :=
  bad (barrierBreak_only sW), (ob 3), { tape := [err "OSError" 0] }
/-- A `Barrier._break` that wakes one -/
theorem barrierBreak_wrong2 : Refuted (barrierBreak_only sW) (barrierBreak_w2 sW) :=
  bad (barrierBreak_only sW), (ob 5), { tape := [ok (ob 2), ok (ob 0), ok (ob 2)] }
/-- A `Barrier._break` that does not have the step `_.notify_all()`, as if it gave None, no or 0 -/
theorem barrierBreak_wrong3 : Refuted (barrierBreak_only sW) (barrierBreak (skip "_.notify_all()" sW)) :=
  bad (barrierBreak_only sW), (ob 5), { tape := [ok (ob 2), ok (ob 0), ok (ob 2)] }
/-- A `Barrier.parties` that gives the threads that wait -/
theorem barrierParties_wrong1 : Refuted (barrierParties_only sW) (barrierParties_w1 sW) :=
  bad (barrierParties_only sW), (ob 0), { tape := [ok (.int 1)] }
/-- A `Barrier.parties` that gives 1 -/
theorem barrierParties_wrong2 : Refuted (barrierParties_only sW) (barrierParties_w2 sW) :=
  bad (barrierParties_only sW), (ob 0), { tape := [ok (.int 1)] }
/-- A `Barrier.parties` that asks for another attribute than `_parties` -/
theorem barrierParties_wrong3 : Refuted (barrierParties_only sW) (barrierParties (swap "_parties" "other" sW)) :=
  bad (barrierParties_only sW), (ob 0), { tape := [ok (.int 1)] }
/-- A `Barrier.n_waiting` that counts the threads that go out -/
theorem barrierNWaiting_wrong1 : Refuted (barrierNWaiting_only sW) (barrierNWaiting_w1 sW) :=
  bad (barrierNWaiting_only sW), (ob 1), { tape := [ok (.int 5)] }
/-- A `Barrier.n_waiting` that counts only the threads that go out -/
theorem barrierNWaiting_wrong2 : Refuted (barrierNWaiting_only sW) (barrierNWaiting_w2 sW) :=
  bad (barrierNWaiting_only sW), (ob 0), { tape := [ok (.int 1)] }
/-- A `Barrier.n_waiting` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem barrierNWaiting_wrong3 : Refuted (barrierNWaiting_only sW) (barrierNWaiting (skip "_ == _" sW)) :=
  bad (barrierNWaiting_only sW), (ob 3), { tape := [ok (ob 4), no] }
/-- A `Barrier.broken` that asks if it is being reset -/
theorem barrierBroken_wrong1 : Refuted (barrierBroken_only sW) (barrierBroken_w1 sW) :=
  bad (barrierBroken_only sW), (ob 3), { tape := [ok (.int (-1))] }
/-- A `Barrier.broken` that takes each state but 0 for broken -/
theorem barrierBroken_wrong2 : Refuted (barrierBroken_only sW) (barrierBroken_w2 sW) :=
  bad (barrierBroken_only sW), (ob 3), { tape := [ok (.int (-1))] }
/-- A `Barrier.broken` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem barrierBroken_wrong3 : Refuted (barrierBroken_only sW) (barrierBroken (skip "_ == _" sW)) :=
  bad (barrierBroken_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [1])] }
end PyLean.CoreLibs.ThreadMod
