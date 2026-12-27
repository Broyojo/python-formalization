import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.Whole

/-! The functions of Whole.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def wholeIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "th:_make_invoke_excepthook" => some (makeInvokeExcepthook W ())
  | "th:_make_invoke_excepthook.invoke_excepthook" => some (invokeExcepthook W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5))
  | "th:Timer.__init__" => some (timerInit W (x.v 0, x.v 1, x.v 2, x.o 3, x.o 4))
  | "th:Timer.cancel" => some (timerCancel W (x.v 0))
  | "th:Timer.run" => some (timerRun W (x.v 0))
  | "th:_MainThread.__init__" => some (mainThreadInit W (x.v 0))
  | "th:_DeleteDummyThreadOnDel.__init__" => some (dummyGuardInit W (x.v 0, x.v 1))
  | "th:_DeleteDummyThreadOnDel.__del__" => some (dummyGuardDel W (x.v 0, x.o 1, x.o 2))
  | "th:_DummyThread.__init__" => some (dummyThreadInit W (x.v 0))
  | "th:_DummyThread.is_alive" => some (dummyThreadIsAlive W (x.v 0))
  | "th:_DummyThread.join" => some (dummyThreadJoin W (x.v 0, x.o 1))
  | "th:_DummyThread._after_fork" => some (dummyThreadAfterFork W (x.v 0, x.o 1))
  | "th:current_thread" => some (currentThread W ())
  | "th:currentThread" => some (currentThreadOld W ())
  | "th:active_count" => some (activeCount W ())
  | "th:activeCount" => some (activeCountOld W ())
  | "th:_enumerate" => some (enumerateInner W ())
  | "th:enumerate" => some (enumerateAll W ())
  | "th:_register_atexit" => some (registerAtexit W (x.v 0, x.v 1, x.v 2))
  | "th:_register_atexit.lambda" => some (registerAtexitCall W (x.v 0, x.v 1, x.v 2))
  | "th:_shutdown" => some (shutdownAll W fuel ())
  | "th:main_thread" => some (mainThread W ())
  | "th:_after_fork" => some (afterForkAll W fuel ())
  | _ => none
end PyLean.CoreLibs.ThreadMod
