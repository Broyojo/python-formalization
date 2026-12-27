import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.Future

/-! The functions of Future.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def futureIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "ba:_result_or_cancel" => some (resultOrCancel W (x.v 0, x.o 1))
  | "ba:Future.__init__" => some (futureInit W (x.v 0))
  | "ba:Future._invoke_callbacks" => some (futureInvokeCallbacks W fuel (x.v 0))
  | "ba:Future.__repr__" => some (futureRepr W (x.v 0))
  | "ba:Future.cancel" => some (futureCancel W (x.v 0))
  | "ba:Future.cancelled" => some (futureCancelled W (x.v 0))
  | "ba:Future.running" => some (futureRunning W (x.v 0))
  | "ba:Future.done" => some (futureDone W (x.v 0))
  | "ba:Future.__get_result" => some (futureGetResult W (x.v 0))
  | "ba:Future.add_done_callback" => some (futureAddDoneCallback W (x.v 0, x.v 1))
  | "ba:Future.result" => some (futureResult W (x.v 0, x.o 1))
  | "ba:Future.exception" => some (futureExceptionOf W (x.v 0, x.o 1))
  | "ba:Future.set_running_or_notify_cancel" => some (futureSetRunningOrNotifyCancel W fuel (x.v 0))
  | "ba:Future.set_result" => some (futureSetResult W fuel (x.v 0, x.v 1))
  | "ba:Future.set_exception" => some (futureSetException W fuel (x.v 0, x.v 1))
  | "ba:Future._get_snapshot" => some (futureGetSnapshot W (x.v 0))
  | _ => none
end PyLean.CoreLibs.FutMod
