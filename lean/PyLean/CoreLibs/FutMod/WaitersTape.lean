import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.Waiters

/-! The functions of Waiters.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def waitersIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "ba:_Waiter.__init__" => some (waiterInit W (x.v 0))
  | "ba:_Waiter.add_result" => some (waiterAddResult W (x.v 0, x.v 1))
  | "ba:_Waiter.add_exception" => some (waiterAddException W (x.v 0, x.v 1))
  | "ba:_Waiter.add_cancelled" => some (waiterAddCancelled W (x.v 0, x.v 1))
  | "ba:_AsCompletedWaiter.__init__" => some (asWaiterInit W (x.v 0))
  | "ba:_AsCompletedWaiter.add_result" => some (asWaiterAddResult W (x.v 0, x.v 1))
  | "ba:_AsCompletedWaiter.add_exception" => some (asWaiterAddException W (x.v 0, x.v 1))
  | "ba:_AsCompletedWaiter.add_cancelled" => some (asWaiterAddCancelled W (x.v 0, x.v 1))
  | "ba:_FirstCompletedWaiter.add_result" => some (firstWaiterAddResult W (x.v 0, x.v 1))
  | "ba:_FirstCompletedWaiter.add_exception" => some (firstWaiterAddException W (x.v 0, x.v 1))
  | "ba:_FirstCompletedWaiter.add_cancelled" => some (firstWaiterAddCancelled W (x.v 0, x.v 1))
  | "ba:_AllCompletedWaiter.__init__" => some (allWaiterInit W (x.v 0, x.v 1, x.v 2))
  | "ba:_AllCompletedWaiter._decrement_pending_calls" => some (allWaiterDecrementPendingCalls W (x.v 0))
  | "ba:_AllCompletedWaiter.add_result" => some (allWaiterAddResult W (x.v 0, x.v 1))
  | "ba:_AllCompletedWaiter.add_exception" => some (allWaiterAddException W (x.v 0, x.v 1))
  | "ba:_AllCompletedWaiter.add_cancelled" => some (allWaiterAddCancelled W (x.v 0, x.v 1))
  | "ba:_AcquireFutures.__init__" => some (acquireFuturesInit W (x.v 0, x.v 1))
  | "ba:_AcquireFutures.__enter__" => some (acquireFuturesEnter W fuel (x.v 0))
  | "ba:_AcquireFutures.__exit__" => some (acquireFuturesExit W fuel (x.v 0, x.v 1))
  | "ba:_create_and_install_waiters" => some (createAndInstallWaiters W fuel (x.v 0, x.v 1))
  | "ba:_yield_finished_futures" => some (yieldFinishedFutures W fuel (x.v 0, x.v 1, x.v 2))
  | _ => none
end PyLean.CoreLibs.FutMod
