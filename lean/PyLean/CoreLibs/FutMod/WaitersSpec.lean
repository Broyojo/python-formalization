import PyLean.CoreLibs.FutMod.Waiters

/-! Lib/concurrent/futures/_base.py: the waiters and `_AcquireFutures`: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `_Waiter.__init__`: `event` is a new `threading.Event()` and `finished_futures` a new list, set in this order. -/
def WaiterInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after Event := W.call "threading.Event()" [];
  put "event" self Event;
  after x' := W.call "[]" [];
  put "finished_futures" self x';
  gives W.none
theorem waiterInit_only : Only (fun a s R => WaiterInitIs W a s (Ret R) (Err R)) (waiterInit W) := by same_p waiterInit WaiterInitIs []
/-- `_Waiter.add_result`: `finished_futures.append(future)`; the event is not set. -/
def WaiterAddResultIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  after finished_futures := W.attr "finished_futures" self;
  then! W.call "_.append(_)" [finished_futures, future];
  gives W.none
theorem waiterAddResult_only : Only (fun a s R => WaiterAddResultIs W a s (Ret R) (Err R)) (waiterAddResult W) := by same_p waiterAddResult WaiterAddResultIs []
/-- `_Waiter.add_exception`: `finished_futures.append(future)`; the event is not set. -/
def WaiterAddExceptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  after finished_futures := W.attr "finished_futures" self;
  then! W.call "_.append(_)" [finished_futures, future];
  gives W.none
theorem waiterAddException_only : Only (fun a s R => WaiterAddExceptionIs W a s (Ret R) (Err R)) (waiterAddException W) := by same_p waiterAddException WaiterAddExceptionIs []
/-- `_Waiter.add_cancelled`: `finished_futures.append(future)`; the event is not set. -/
def WaiterAddCancelledIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  after finished_futures := W.attr "finished_futures" self;
  then! W.call "_.append(_)" [finished_futures, future];
  gives W.none
theorem waiterAddCancelled_only : Only (fun a s R => WaiterAddCancelledIs W a s (Ret R) (Err R)) (waiterAddCancelled W) := by same_p waiterAddCancelled WaiterAddCancelledIs []
/-- `_AsCompletedWaiter.__init__`: `__init__` of `_Waiter`, then `lock` is a new `threading.Lock()`. -/
def AsWaiterInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "super(_AsCompletedWaiter, _).__init__()" [self];
  after Lock := W.call "threading.Lock()" [];
  put "lock" self Lock;
  gives W.none
theorem asWaiterInit_only : Only (fun a s R => AsWaiterInitIs W a s (Ret R) (Err R)) (asWaiterInit W) := by same_p asWaiterInit AsWaiterInitIs []
/-- `_AsCompletedWaiter.add_result`: With `lock` held: `add_result` of `_Waiter`, then `event.set()`, in this order. -/
def AsWaiterAddResultIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  after lock := W.attr "lock" self;
  WithE W h lock s k fun _ s k h =>
  then! W.call "super(_AsCompletedWaiter, _).add_result(_)" [self, future];
  after event := W.attr "event" self;
  then! W.call "_.set()" [event];
  gives W.none
theorem asWaiterAddResult_only : Only (fun a s R => AsWaiterAddResultIs W a s (Ret R) (Err R)) (asWaiterAddResult W) := by same_p asWaiterAddResult AsWaiterAddResultIs []
/-- `_AsCompletedWaiter.add_exception`: With `lock` held: `add_exception` of `_Waiter`, then `event.set()`, in this order. -/
def AsWaiterAddExceptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  after lock := W.attr "lock" self;
  WithE W h lock s k fun _ s k h =>
  then! W.call "super(_AsCompletedWaiter, _).add_exception(_)" [self, future];
  after event := W.attr "event" self;
  then! W.call "_.set()" [event];
  gives W.none
theorem asWaiterAddException_only : Only (fun a s R => AsWaiterAddExceptionIs W a s (Ret R) (Err R)) (asWaiterAddException W) := by same_p asWaiterAddException AsWaiterAddExceptionIs []
/-- `_AsCompletedWaiter.add_cancelled`: With `lock` held: `add_cancelled` of `_Waiter`, then `event.set()`, in this order. -/
def AsWaiterAddCancelledIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  after lock := W.attr "lock" self;
  WithE W h lock s k fun _ s k h =>
  then! W.call "super(_AsCompletedWaiter, _).add_cancelled(_)" [self, future];
  after event := W.attr "event" self;
  then! W.call "_.set()" [event];
  gives W.none
theorem asWaiterAddCancelled_only : Only (fun a s R => AsWaiterAddCancelledIs W a s (Ret R) (Err R)) (asWaiterAddCancelled W) := by same_p asWaiterAddCancelled AsWaiterAddCancelledIs []
/-- `_FirstCompletedWaiter.add_result`: `super().add_result(future)`, then `event.set()`, in this order. -/
def FirstWaiterAddResultIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  then! W.call "super().add_result(_)" [self, future];
  after event := W.attr "event" self;
  then! W.call "_.set()" [event];
  gives W.none
theorem firstWaiterAddResult_only : Only (fun a s R => FirstWaiterAddResultIs W a s (Ret R) (Err R)) (firstWaiterAddResult W) := by same_p firstWaiterAddResult FirstWaiterAddResultIs []
/-- `_FirstCompletedWaiter.add_exception`: `super().add_exception(future)`, then `event.set()`, in this order. -/
def FirstWaiterAddExceptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  then! W.call "super().add_exception(_)" [self, future];
  after event := W.attr "event" self;
  then! W.call "_.set()" [event];
  gives W.none
theorem firstWaiterAddException_only : Only (fun a s R => FirstWaiterAddExceptionIs W a s (Ret R) (Err R)) (firstWaiterAddException W) := by same_p firstWaiterAddException FirstWaiterAddExceptionIs []
/-- `_FirstCompletedWaiter.add_cancelled`: `super().add_cancelled(future)`, then `event.set()`, in this order. -/
def FirstWaiterAddCancelledIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  then! W.call "super().add_cancelled(_)" [self, future];
  after event := W.attr "event" self;
  then! W.call "_.set()" [event];
  gives W.none
theorem firstWaiterAddCancelled_only : Only (fun a s R => FirstWaiterAddCancelledIs W a s (Ret R) (Err R)) (firstWaiterAddCancelled W) := by same_p firstWaiterAddCancelled FirstWaiterAddCancelledIs []
/-- `_AllCompletedWaiter.__init__`: `num_pending_calls` and `stop_on_exception` are the arguments, `lock` is a new `threading.Lock()`, then `super().__init__()`, in this order. -/
def AllWaiterInitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let num_pending_calls := a.2.1
  let stop_on_exception := a.2.2
  put "num_pending_calls" self num_pending_calls;
  put "stop_on_exception" self stop_on_exception;
  after Lock := W.call "threading.Lock()" [];
  put "lock" self Lock;
  then! W.call "super().__init__()" [self];
  gives W.none
theorem allWaiterInit_only : Only (fun a s R => AllWaiterInitIs W a s (Ret R) (Err R)) (allWaiterInit W) := by same_p allWaiterInit AllWaiterInitIs []
/-- `_AllCompletedWaiter._decrement_pending_calls`: With `lock` held: `num_pending_calls` is one less, and if it is false (0) then, `event.set()`. Below zero the event is not set. -/
def AllWaiterDecrementPendingCallsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "lock" self;
  WithE W h lock s k fun _ s k h =>
  after num_pending_calls := W.attr "num_pending_calls" self;
  after val := W.call "_ -= _" [num_pending_calls, (W.int 1)];
  put "num_pending_calls" self val;
  after num_pending_calls2 := W.attr "num_pending_calls" self;
  after b := W.truth num_pending_calls2;
  if b = false then
    after event := W.attr "event" self;
    then! W.call "_.set()" [event];
    gives W.none
  else
    gives W.none
theorem allWaiterDecrementPendingCalls_only : Only (fun a s R => AllWaiterDecrementPendingCallsIs W a s (Ret R) (Err R)) (allWaiterDecrementPendingCalls W) := by same_p allWaiterDecrementPendingCalls AllWaiterDecrementPendingCallsIs []
/-- `_AllCompletedWaiter.add_result`: `super().add_result(future)`, then `_decrement_pending_calls()`. -/
def AllWaiterAddResultIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  then! W.call "super().add_result(_)" [self, future];
  then! W.call "_._decrement_pending_calls()" [self];
  gives W.none
theorem allWaiterAddResult_only : Only (fun a s R => AllWaiterAddResultIs W a s (Ret R) (Err R)) (allWaiterAddResult W) := by same_p allWaiterAddResult AllWaiterAddResultIs []
/-- `_AllCompletedWaiter.add_exception`: `super().add_exception(future)`; then `event.set()` if `stop_on_exception` is true, else `_decrement_pending_calls()`. -/
def AllWaiterAddExceptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  then! W.call "super().add_exception(_)" [self, future];
  after stop_on_exception := W.attr "stop_on_exception" self;
  after b := W.truth stop_on_exception;
  if b = true then
    after event := W.attr "event" self;
    then! W.call "_.set()" [event];
    gives W.none
  else
    then! W.call "_._decrement_pending_calls()" [self];
    gives W.none
theorem allWaiterAddException_only : Only (fun a s R => AllWaiterAddExceptionIs W a s (Ret R) (Err R)) (allWaiterAddException W) := by same_p allWaiterAddException AllWaiterAddExceptionIs []
/-- `_AllCompletedWaiter.add_cancelled`: `super().add_cancelled(future)`, then `_decrement_pending_calls()`. -/
def AllWaiterAddCancelledIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let future := a.2
  then! W.call "super().add_cancelled(_)" [self, future];
  then! W.call "_._decrement_pending_calls()" [self];
  gives W.none
theorem allWaiterAddCancelled_only : Only (fun a s R => AllWaiterAddCancelledIs W a s (Ret R) (Err R)) (allWaiterAddCancelled W) := by same_p allWaiterAddCancelled AllWaiterAddCancelledIs []
/-- `_AcquireFutures.__init__`: `futures` becomes `sorted(futures, key=id)`. -/
def AcquireFuturesInitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let futures := a.2
  after sorted := W.call "sorted(_, key=_)" [futures, (W.glob "id")];
  put "futures" self sorted;
  gives W.none
theorem acquireFuturesInit_only : Only (fun a s R => AcquireFuturesInitIs W a s (Ret R) (Err R)) (acquireFuturesInit W) := by same_p acquireFuturesInit AcquireFuturesInitIs []
/-- `_AcquireFutures.__enter__`: `_condition.acquire()` of each of `futures`, in their order. None is given. If one raises, those before it stay acquired. -/
def AcquireFuturesEnterIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after futures := W.attr "futures" self;
  Over W h n futures () (fun (u : Unit) future s k =>
    after condition := W.attr "_condition" future;
    then! W.call "_.acquire()" [condition];
    gives ()) s fun u2 s =>
  gives W.none
theorem acquireFuturesEnter_only (n : Nat) : Only (fun a s R => AcquireFuturesEnterIs W n a s (Ret R) (Err R)) (acquireFuturesEnter W n) := by same_p acquireFuturesEnter AcquireFuturesEnterIs []
/-- `_AcquireFutures.__exit__`: `_condition.release()` of each of `futures`, in their order; the arguments are not looked at and None is given, so an exception goes on. If one raises, those after it stay acquired. -/
def AcquireFuturesExitIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let args := a.2
  after futures := W.attr "futures" self;
  Over W h n futures () (fun (u : Unit) future s k =>
    after condition := W.attr "_condition" future;
    then! W.call "_.release()" [condition];
    gives ()) s fun u2 s =>
  gives W.none
theorem acquireFuturesExit_only (n : Nat) : Only (fun a s R => AcquireFuturesExitIs W n a s (Ret R) (Err R)) (acquireFuturesExit W n) := by same_p acquireFuturesExit AcquireFuturesExitIs []
/-- `_create_and_install_waiters`: For `_AS_COMPLETED` a new `_AsCompletedWaiter()`, for `FIRST_COMPLETED` a new `_FirstCompletedWaiter()`. Else the futures whose `_state` is neither CANCELLED_AND_NOTIFIED nor FINISHED are counted, and it is `_AllCompletedWaiter(count, stop_on_exception=...)`, True for `FIRST_EXCEPTION` and False for `ALL_COMPLETED`; any other `return_when` is ValueError(`Invalid return condition: %r` % return_when), and no waiter is added. Then the waiter is appended to `_waiters` of each future and given. -/
def CreateAndInstallWaitersIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fs := a.1
  let return_when := a.2
  after b := W.test "_ == _" [return_when, (W.s "_AS_COMPLETED")];
  let k := fun (st : O × O) (s : U) => (
    Over W h n fs () (fun (u : Unit) f2 s k =>
      after waiters := W.attr "_waiters" f2;
      then! W.call "_.append(_)" [waiters, st.2];
      gives ()) s fun u2 s =>
    gives st.2 : Prop)
  if b = true then
    after waiter := W.call "_AsCompletedWaiter()" [];
    gives (W.none, waiter)
  else
    after b2 := W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")];
    if b2 = true then
      after waiter2 := W.call "_FirstCompletedWaiter()" [];
      gives (W.none, waiter2)
    else
      Over W h n fs [] (fun (l' : List O) f s k =>
        after state := W.attr "_state" f;
        let k := fun (b3 : Bool) (s : U) => (
          gives (l' ++ [(W.bool !b3)]) : Prop)
        after b4 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
        if b4 = true then
          gives true
        else
          after b5 := W.test "_ == _" [state, (W.s "FINISHED")];
          gives b5) s fun items s =>
      after pending_count := W.call "sum(_)" [(W.lst items)];
      after b6 := W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")];
      if b6 = true then
        after waiter3 := W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool true)];
        gives (W.none, waiter3)
      else
        after b7 := W.test "_ == _" [return_when, (W.s "ALL_COMPLETED")];
        if b7 = true then
          after waiter4 := W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool false)];
          gives (W.none, waiter4)
        else
          after val := W.call "_ % _" [(W.s "Invalid return condition: %r"), return_when];
          h (W.exc "ValueError" [val]) s
theorem createAndInstallWaiters_only (n : Nat) : Only (fun a s R => CreateAndInstallWaitersIs W n a s (Ret R) (Err R)) (createAndInstallWaiters W n) := by same_p createAndInstallWaiters CreateAndInstallWaitersIs []
/-- `_yield_finished_futures`: While `fs` is true: `f` is `fs[-1]`; it is removed from each of `ref_collect`, then, with `f._condition` held, `waiter` from its `_waiters`; then `fs.pop()` is yielded, with no lock held. So the list is given from its end. An exception at the `yield` goes out, and then that future is not in `fs` any more. -/
def YieldFinishedFuturesIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fs := a.1
  let waiter := a.2.1
  let ref_collect := a.2.2
  While W h (fun (u : Unit) s k =>
    after b := W.truth fs;
    if b = true then
      after f := W.call "_[_]" [fs, (W.int (-1))];
      Over W h n ref_collect () (fun (u2 : Unit) futures_set s k =>
        then! W.call "_.remove(_)" [futures_set, f];
        gives ()) s fun u3 s =>
      after condition := W.attr "_condition" f;
      let k := fun (u4 : Unit) (s : U) => (
        after pop := W.call "_.pop()" [fs];
        then! W.call "yield _" [pop];
        gives (.inl ()) : Prop)
      WithE W h condition s k fun _ s k h =>
      after waiters := W.attr "_waiters" f;
      then! W.call "_.remove(_)" [waiters, waiter];
      gives ()
    else
      gives (.inr ())) n () s fun u5 s =>
  gives W.none
theorem yieldFinishedFutures_only (n : Nat) : Only (fun a s R => YieldFinishedFuturesIs W n a s (Ret R) (Err R)) (yieldFinishedFutures W n) := by same_p yieldFinishedFutures YieldFinishedFuturesIs []
end
end PyLean.CoreLibs.FutMod
