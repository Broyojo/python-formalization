import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.Locks

/-! The functions of Locks.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def locksIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "th:setprofile" => some (setprofile W (x.v 0))
  | "th:setprofile_all_threads" => some (setprofileAllThreads W (x.v 0))
  | "th:getprofile" => some (getprofile W ())
  | "th:settrace" => some (settrace W (x.v 0))
  | "th:settrace_all_threads" => some (settraceAllThreads W (x.v 0))
  | "th:gettrace" => some (gettrace W ())
  | "th:RLock" => some (rlockNew W ())
  | "th:_RLock.__init__" => some (rlockInit W (x.v 0))
  | "th:_RLock.__repr__" => some (rlockRepr W (x.v 0))
  | "th:_RLock._at_fork_reinit" => some (rlockAtForkReinit W (x.v 0))
  | "th:_RLock.acquire" => some (rlockAcquire W (x.v 0, x.o 1, x.o 2))
  | "th:_RLock.release" => some (rlockRelease W (x.v 0))
  | "th:_RLock.__exit__" => some (rlockExit W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "th:_RLock.locked" => some (rlockLocked W (x.v 0))
  | "th:_RLock._acquire_restore" => some (rlockAcquireRestore W (x.v 0, x.v 1))
  | "th:_RLock._release_save" => some (rlockReleaseSave W (x.v 0))
  | "th:_RLock._is_owned" => some (rlockIsOwned W (x.v 0))
  | "th:_RLock._recursion_count" => some (rlockRecursionCount W (x.v 0))
  | "th:Condition.__init__" => some (conditionInit W (x.v 0, x.o 1))
  | "th:Condition._at_fork_reinit" => some (conditionAtForkReinit W (x.v 0))
  | "th:Condition.__enter__" => some (conditionEnter W (x.v 0))
  | "th:Condition.__exit__" => some (conditionExit W (x.v 0, x.v 1))
  | "th:Condition.__repr__" => some (conditionRepr W (x.v 0))
  | "th:Condition._release_save" => some (conditionReleaseSave W (x.v 0))
  | "th:Condition._acquire_restore" => some (conditionAcquireRestore W (x.v 0, x.v 1))
  | "th:Condition._is_owned" => some (conditionIsOwned W (x.v 0))
  | "th:Condition.wait" => some (conditionWait W (x.v 0, x.o 1))
  | "th:Condition.wait_for" => some (conditionWaitFor W fuel (x.v 0, x.v 1, x.o 2))
  | "th:Condition.notify" => some (conditionNotify W fuel (x.v 0, x.o 1))
  | "th:Condition.notify_all" => some (conditionNotifyAll W (x.v 0))
  | "th:Condition.notifyAll" => some (conditionNotifyAllOld W (x.v 0))
  | _ => none
end PyLean.CoreLibs.ThreadMod
