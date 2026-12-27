import PyLean.TextLibs.Tf.WrongName
import PyLean.TextLibs.Tf.WrongFile
import PyLean.TextLibs.Tf.WrongSpool

/-! `_RandomNameSequence.__iter__` gives the object itself: a function that raises, gives another object or changes the state is another one. -/

namespace PyLean.TextLibs.Tf
open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise)
theorem seqIter_wrong1 : Refuted (seqIter_only (U := Nat) (O := V)) (fun a => raise a) := fun h => by have := (h (ob 1) 0 (.ok (ob 1), 0)).1 rfl; cases this
theorem seqIter_wrong2 : Refuted (seqIter_only (U := Nat) (O := V)) (fun a s => (.ok a, s + 1)) := fun h => by have := (h (ob 1) 0 (.ok (ob 1), 0)).1 rfl; cases this
theorem seqIter_wrong3 : Refuted (seqIter_only (U := Nat) (O := V)) (fun _ => pure (ob 0)) := fun h => by have := (h (ob 1) 0 (.ok (ob 1), 0)).1 rfl; cases this
end PyLean.TextLibs.Tf
