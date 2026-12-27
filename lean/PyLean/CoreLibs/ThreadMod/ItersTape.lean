import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.Iters

/-! The functions of Iters.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def itersIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "th:serialize_iterator.__init__" => some (serialInit W (x.v 0, x.v 1))
  | "th:serialize_iterator.__iter__" => some (serialIter W (x.v 0))
  | "th:serialize_iterator.__next__" => some (serialNext W (x.v 0))
  | "th:serialize_iterator.send" => some (serialSend W (x.v 0, x.v 1))
  | "th:serialize_iterator.throw" => some (serialThrow W (x.v 0, x.v 1))
  | "th:serialize_iterator.close" => some (serialClose W (x.v 0))
  | "th:synchronized_iterator" => some (synchronizedIterator W (x.v 0))
  | "th:synchronized_iterator.inner" => some (synchronizedIteratorInner W (x.v 0, x.v 1, x.v 2))
  | "th:concurrent_tee" => some (concurrentTee W fuel (x.v 0, x.o 1))
  | "th:_concurrent_tee.__init__" => some (teeInit W (x.v 0, x.v 1))
  | "th:_concurrent_tee.__iter__" => some (teeIter W (x.v 0))
  | "th:_concurrent_tee.__next__" => some (teeNext W (x.v 0))
  | _ => none
end PyLean.CoreLibs.ThreadMod
