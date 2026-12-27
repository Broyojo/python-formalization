import PyLean.CoreLibs.FutMod.Future

/-! Lib/concurrent/futures/_base.py: `Future`: what each function returns, raises, changes and calls, for every outside -/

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

/-- `_result_or_cancel`: Gives or raises what `fut.result(timeout)` does, with the timeout passed on, None if it is left out; `fut.cancel()` is called after it in each case. -/
def ResultOrCancelIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fut := a.1
  let timeout := a.2.getD W.none
  let k0 := k
  let h0 := h
  let k := fun (v0 : O) (s : U) => (
    then! W.call "_.cancel()" [fut];
    k0 v0 s : Prop)
  let h := fun (e0 : O) (s : U) => (
    then! W.call "_.cancel()" [fut];
    h0 e0 s : Prop)
  after result := W.call "_.result(_)" [fut, timeout];
  gives result
theorem resultOrCancel_only : Only (fun a s R => ResultOrCancelIs W a s (Ret R) (Err R)) (resultOrCancel W) := by same_p resultOrCancel ResultOrCancelIs []
/-- `Future.__init__`: `_condition` is a new `threading.Condition()`, `_state` PENDING, `_result` and `_exception` None, `_waiters` and `_done_callbacks` a new list each, set in this order. -/
def FutureInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after Condition := W.call "threading.Condition()" [];
  put "_condition" self Condition;
  put "_state" self (W.s "PENDING");
  put "_result" self W.none;
  put "_exception" self W.none;
  after x' := W.call "[]" [];
  put "_waiters" self x';
  after x'2 := W.call "[]" [];
  put "_done_callbacks" self x'2;
  gives W.none
theorem futureInit_only : Only (fun a s R => FutureInitIs W a s (Ret R) (Err R)) (futureInit W) := by same_p futureInit FutureInitIs []
/-- `Future._invoke_callbacks`: Each of `_done_callbacks` is called with the future, in the order of the list. An Exception of a callback goes to `LOGGER.exception('exception calling callback for %r', self)` and the next one is called; an exception that is no Exception goes out, and the rest is not called. -/
def FutureInvokeCallbacksIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after done_callbacks := W.attr "_done_callbacks" self;
  Over W h n done_callbacks () (fun (u : Unit) callback s k =>
    let h := fun (exc : O) (s : U) => (
      if W.isExc "Exception" exc = true then
        then! W.call "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self];
        gives ()
      else
        h exc s : Prop)
    then! W.call "_(_)" [callback, self];
    gives ()) s fun u2 s =>
  gives W.none
theorem futureInvokeCallbacks_only (n : Nat) : Only (fun a s R => FutureInvokeCallbacksIs W n a s (Ret R) (Err R)) (futureInvokeCallbacks W n) := by same_p futureInvokeCallbacks FutureInvokeCallbacksIs []
/-- `Future.__repr__`: With `_condition` held: `<C at H state=S raised E>` if `_state` is FINISHED and `_exception` is true, `<C at H state=S returned R>` if it is FINISHED else, and `<C at H state=S>` in another state: C is the name of the class, H `%#x` of `id(self)`, S what the map of the module has for `_state`, E and R the names of the classes of the exception and of the result. -/
def FutureReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  after b := W.test "_ == _" [state, (W.s "FINISHED")];
  if b = true then
    after exception := W.attr "_exception" self;
    after b2 := W.truth exception;
    if b2 = true then
      after class' := W.attr "__class__" self;
      after name := W.attr "__name__" class';
      after id := W.call "id(_)" [self];
      after format := W.call "format(_, '#x')" [id];
      after state2 := W.attr "_state" self;
      after item := W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state2];
      after exception2 := W.attr "_exception" self;
      after class'2 := W.attr "__class__" exception2;
      after name2 := W.attr "__name__" class'2;
      after txt := W.text name;
      after txt2 := W.text format;
      after txt3 := W.text item;
      after txt4 := W.text name2;
      gives (W.str (cs "<" ++ txt ++ cs " at " ++ txt2 ++ cs " state=" ++ txt3 ++ cs " raised " ++ txt4 ++ cs ">"))
    else
      after class'3 := W.attr "__class__" self;
      after name3 := W.attr "__name__" class'3;
      after id2 := W.call "id(_)" [self];
      after format2 := W.call "format(_, '#x')" [id2];
      after state3 := W.attr "_state" self;
      after item2 := W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state3];
      after result := W.attr "_result" self;
      after class'4 := W.attr "__class__" result;
      after name4 := W.attr "__name__" class'4;
      after txt5 := W.text name3;
      after txt6 := W.text format2;
      after txt7 := W.text item2;
      after txt8 := W.text name4;
      gives (W.str (cs "<" ++ txt5 ++ cs " at " ++ txt6 ++ cs " state=" ++ txt7 ++ cs " returned " ++ txt8 ++ cs ">"))
  else
    after class'5 := W.attr "__class__" self;
    after name5 := W.attr "__name__" class'5;
    after id3 := W.call "id(_)" [self];
    after format3 := W.call "format(_, '#x')" [id3];
    after state4 := W.attr "_state" self;
    after item3 := W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state4];
    after txt9 := W.text name5;
    after txt10 := W.text format3;
    after txt11 := W.text item3;
    gives (W.str (cs "<" ++ txt9 ++ cs " at " ++ txt10 ++ cs " state=" ++ txt11 ++ cs ">"))
theorem futureRepr_only : Only (fun a s R => FutureReprIs W a s (Ret R) (Err R)) (futureRepr W) := by same_p futureRepr FutureReprIs []
/-- `Future.cancel`: With `_condition` held: False if `_state` is RUNNING or FINISHED, True if it is CANCELLED or CANCELLED_AND_NOTIFIED, with no change. Else `_state` is CANCELLED and `_condition.notify_all()` is called; after the lock is free, `_invoke_callbacks()`, and True is given. -/
def FutureCancelIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after condition := W.attr "_condition" self;
  let k := fun (left : Bool × O) (s : U) => (
    if left.1 = true then
      gives left.2
    else
      then! W.call "_._invoke_callbacks()" [self];
      gives (W.bool true) : Prop)
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      gives (true, (W.bool false))
    else
      after state2 := W.attr "_state" self;
      let k := fun (b4 : Bool) (s : U) => (
        if b4 = true then
          gives (true, (W.bool true))
        else
          put "_state" self (W.s "CANCELLED");
          after condition2 := W.attr "_condition" self;
          then! W.call "_.notify_all()" [condition2];
          gives (false, W.none) : Prop)
      after b5 := W.test "_ == _" [state2, (W.s "CANCELLED")];
      if b5 = true then
        gives true
      else
        after b6 := W.test "_ == _" [state2, (W.s "CANCELLED_AND_NOTIFIED")];
        gives b6 : Prop)
  after b2 := W.test "_ == _" [state, (W.s "RUNNING")];
  if b2 = true then
    gives true
  else
    after b3 := W.test "_ == _" [state, (W.s "FINISHED")];
    gives b3
theorem futureCancel_only : Only (fun a s R => FutureCancelIs W a s (Ret R) (Err R)) (futureCancel W) := by same_p futureCancel FutureCancelIs []
/-- `Future.cancelled`: With `_condition` held: True if `_state` is CANCELLED or CANCELLED_AND_NOTIFIED, else False. -/
def FutureCancelledIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  let k := fun (b : Bool) (s : U) => (
    gives (W.bool b) : Prop)
  after b2 := W.test "_ == _" [state, (W.s "CANCELLED")];
  if b2 = true then
    gives true
  else
    after b3 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
    gives b3
theorem futureCancelled_only : Only (fun a s R => FutureCancelledIs W a s (Ret R) (Err R)) (futureCancelled W) := by same_p futureCancelled FutureCancelledIs []
/-- `Future.running`: With `_condition` held: gives `_state == RUNNING`. -/
def FutureRunningIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  after val := W.call "_ == _" [state, (W.s "RUNNING")];
  gives val
theorem futureRunning_only : Only (fun a s R => FutureRunningIs W a s (Ret R) (Err R)) (futureRunning W) := by same_p futureRunning FutureRunningIs []
/-- `Future.done`: With `_condition` held: True if `_state` is CANCELLED, CANCELLED_AND_NOTIFIED or FINISHED, else False. -/
def FutureDoneIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  let k := fun (b : Bool) (s : U) => (
    gives (W.bool b) : Prop)
  after b2 := W.test "_ == _" [state, (W.s "CANCELLED")];
  if b2 = true then
    gives true
  else
    after b3 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
    if b3 = true then
      gives true
    else
      after b4 := W.test "_ == _" [state, (W.s "FINISHED")];
      gives b4
theorem futureDone_only : Only (fun a s R => FutureDoneIs W a s (Ret R) (Err R)) (futureDone W) := by same_p futureDone FutureDoneIs []
/-- `Future.__get_result`: Raises `_exception` if it is not None, as it is, also a false one; if it is no exception, that is the TypeError of `raise`. Else gives `_result`. -/
def FutureGetResultIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after exception := W.attr "_exception" self;
  if W.isNone exception = false then
    after exception2 := W.attr "_exception" self;
    if W.isExc "BaseException" exception2 = true then
      h exception2 s
    else
      h (W.exc "TypeError" [W.s "exceptions must derive from BaseException"]) s
  else
    after result := W.attr "_result" self;
    gives result
theorem futureGetResult_only : Only (fun a s R => FutureGetResultIs W a s (Ret R) (Err R)) (futureGetResult W) := by same_p futureGetResult FutureGetResultIs []
/-- `Future.add_done_callback`: If `_state` is CANCELLED, CANCELLED_AND_NOTIFIED or FINISHED, asked with `_condition` held, `fn(self)` is called at once, after the lock is free: an Exception of it goes to `LOGGER.exception('exception calling callback for %r', self)`, another exception goes out. Else `fn` is appended to `_done_callbacks`. None is given. -/
def FutureAddDoneCallbackIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let fn := a.2
  after condition := W.attr "_condition" self;
  let k := fun (left : Bool × O) (s : U) => (
    if left.1 = true then
      gives left.2
    else
      let h := fun (exc : O) (s : U) => (
        if W.isExc "Exception" exc = true then
          then! W.call "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self];
          gives W.none
        else
          h exc s : Prop)
      then! W.call "_(_)" [fn, self];
      gives W.none : Prop)
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  let k := fun (b : Bool) (s : U) => (
    if b = false then
      after done_callbacks := W.attr "_done_callbacks" self;
      then! W.call "_.append(_)" [done_callbacks, fn];
      gives (true, W.none)
    else
      gives (false, W.none) : Prop)
  after b2 := W.test "_ == _" [state, (W.s "CANCELLED")];
  if b2 = true then
    gives true
  else
    after b3 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
    if b3 = true then
      gives true
    else
      after b4 := W.test "_ == _" [state, (W.s "FINISHED")];
      gives b4
theorem futureAddDoneCallback_only : Only (fun a s R => FutureAddDoneCallbackIs W a s (Ret R) (Err R)) (futureAddDoneCallback W) := by same_p futureAddDoneCallback FutureAddDoneCallbackIs []
/-- `Future.result`: With `_condition` held: CancelledError() if `_state` is CANCELLED or CANCELLED_AND_NOTIFIED, and what `__get_result()` gives or raises if it is FINISHED. Else `_condition.wait(timeout)` once, with the timeout passed on; then the same two questions about the state as it is now, and TimeoutError() if neither holds, whatever `wait` gave. -/
def FutureResultIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      h (W.exc "CancelledError" []) s
    else
      after state2 := W.attr "_state" self;
      after b4 := W.test "_ == _" [state2, (W.s "FINISHED")];
      if b4 = true then
        after get_result := W.call "_.__get_result()" [self];
        gives get_result
      else
        after condition2 := W.attr "_condition" self;
        then! W.call "_.wait(_)" [condition2, timeout];
        after state3 := W.attr "_state" self;
        let k := fun (b5 : Bool) (s : U) => (
          if b5 = true then
            h (W.exc "CancelledError" []) s
          else
            after state4 := W.attr "_state" self;
            after b8 := W.test "_ == _" [state4, (W.s "FINISHED")];
            if b8 = true then
              after get_result2 := W.call "_.__get_result()" [self];
              gives get_result2
            else
              h (W.exc "TimeoutError" []) s : Prop)
        after b6 := W.test "_ == _" [state3, (W.s "CANCELLED")];
        if b6 = true then
          gives true
        else
          after b7 := W.test "_ == _" [state3, (W.s "CANCELLED_AND_NOTIFIED")];
          gives b7 : Prop)
  after b2 := W.test "_ == _" [state, (W.s "CANCELLED")];
  if b2 = true then
    gives true
  else
    after b3 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
    gives b3
theorem futureResult_only : Only (fun a s R => FutureResultIs W a s (Ret R) (Err R)) (futureResult W) := by same_p futureResult FutureResultIs []
/-- `Future.exception`: With `_condition` held: CancelledError() if `_state` is CANCELLED or CANCELLED_AND_NOTIFIED, and `_exception`, given and not raised, if it is FINISHED. Else `_condition.wait(timeout)` once, with the timeout passed on; then the same two questions about the state as it is now, and TimeoutError() if neither holds, whatever `wait` gave. -/
def FutureExceptionOfIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      h (W.exc "CancelledError" []) s
    else
      after state2 := W.attr "_state" self;
      after b4 := W.test "_ == _" [state2, (W.s "FINISHED")];
      if b4 = true then
        after exception := W.attr "_exception" self;
        gives exception
      else
        after condition2 := W.attr "_condition" self;
        then! W.call "_.wait(_)" [condition2, timeout];
        after state3 := W.attr "_state" self;
        let k := fun (b5 : Bool) (s : U) => (
          if b5 = true then
            h (W.exc "CancelledError" []) s
          else
            after state4 := W.attr "_state" self;
            after b8 := W.test "_ == _" [state4, (W.s "FINISHED")];
            if b8 = true then
              after exception2 := W.attr "_exception" self;
              gives exception2
            else
              h (W.exc "TimeoutError" []) s : Prop)
        after b6 := W.test "_ == _" [state3, (W.s "CANCELLED")];
        if b6 = true then
          gives true
        else
          after b7 := W.test "_ == _" [state3, (W.s "CANCELLED_AND_NOTIFIED")];
          gives b7 : Prop)
  after b2 := W.test "_ == _" [state, (W.s "CANCELLED")];
  if b2 = true then
    gives true
  else
    after b3 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
    gives b3
theorem futureExceptionOf_only : Only (fun a s R => FutureExceptionOfIs W a s (Ret R) (Err R)) (futureExceptionOf W) := by same_p futureExceptionOf FutureExceptionOfIs []
/-- `Future.set_running_or_notify_cancel`: With `_condition` held: if `_state` is CANCELLED it becomes CANCELLED_AND_NOTIFIED, `add_cancelled(self)` is called on each of `_waiters`, and False is given; if it is PENDING it becomes RUNNING and True is given; else `LOGGER.critical('Future %s in unexpected state: %s', id(self), _state)` and RuntimeError(`Future in unexpected state`), with no change. -/
def FutureSetRunningOrNotifyCancelIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after condition := W.attr "_condition" self;
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  after b := W.test "_ == _" [state, (W.s "CANCELLED")];
  if b = true then
    put "_state" self (W.s "CANCELLED_AND_NOTIFIED");
    after waiters := W.attr "_waiters" self;
    Over W h n waiters () (fun (u : Unit) waiter s k =>
      then! W.call "_.add_cancelled(_)" [waiter, self];
      gives ()) s fun u2 s =>
    gives (W.bool false)
  else
    after state2 := W.attr "_state" self;
    after b2 := W.test "_ == _" [state2, (W.s "PENDING")];
    if b2 = true then
      put "_state" self (W.s "RUNNING");
      gives (W.bool true)
    else
      after id := W.call "id(_)" [self];
      after state3 := W.attr "_state" self;
      then! W.call "LOGGER.critical(_, _, _)" [(W.s "Future %s in unexpected state: %s"), id, state3];
      h (W.exc "RuntimeError" [(W.s "Future in unexpected state")]) s
theorem futureSetRunningOrNotifyCancel_only (n : Nat) : Only (fun a s R => FutureSetRunningOrNotifyCancelIs W n a s (Ret R) (Err R)) (futureSetRunningOrNotifyCancel W n) := by same_p futureSetRunningOrNotifyCancel FutureSetRunningOrNotifyCancelIs []
/-- `Future.set_result`: With `_condition` held: if `_state` is CANCELLED, CANCELLED_AND_NOTIFIED or FINISHED, InvalidStateError with the text `S: R` of the state and the repr of the future, and nothing changes. Else `_result` is the argument, then `_state` is FINISHED, `add_result(self)` is called on each of `_waiters`, then `_condition.notify_all()`. After the lock is free, `_invoke_callbacks()`; None is given. -/
def FutureSetResultIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let result := a.2
  after condition := W.attr "_condition" self;
  let k := fun (u : Unit) (s : U) => (
    then! W.call "_._invoke_callbacks()" [self];
    gives W.none : Prop)
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  after b := W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" [state];
  if b = true then
    after state2 := W.attr "_state" self;
    after txt := W.text state2;
    after txt2 := W.repr self;
    h (W.exc "InvalidStateError" [(W.str (txt ++ cs ": " ++ txt2))]) s
  else
    put "_result" self result;
    put "_state" self (W.s "FINISHED");
    after waiters := W.attr "_waiters" self;
    Over W h n waiters () (fun (u2 : Unit) waiter s k =>
      then! W.call "_.add_result(_)" [waiter, self];
      gives ()) s fun u3 s =>
    after condition2 := W.attr "_condition" self;
    then! W.call "_.notify_all()" [condition2];
    gives ()
theorem futureSetResult_only (n : Nat) : Only (fun a s R => FutureSetResultIs W n a s (Ret R) (Err R)) (futureSetResult W n) := by same_p futureSetResult FutureSetResultIs []
/-- `Future.set_exception`: With `_condition` held: if `_state` is CANCELLED, CANCELLED_AND_NOTIFIED or FINISHED, InvalidStateError with the text `S: R` of the state and the repr of the future, and nothing changes. Else `_exception` is the argument, whatever object that is, then `_state` is FINISHED, `add_exception(self)` is called on each of `_waiters`, then `_condition.notify_all()`. After the lock is free, `_invoke_callbacks()`; None is given. -/
def FutureSetExceptionIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let exception := a.2
  after condition := W.attr "_condition" self;
  let k := fun (u : Unit) (s : U) => (
    then! W.call "_._invoke_callbacks()" [self];
    gives W.none : Prop)
  WithE W h condition s k fun _ s k h =>
  after state := W.attr "_state" self;
  after b := W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" [state];
  if b = true then
    after state2 := W.attr "_state" self;
    after txt := W.text state2;
    after txt2 := W.repr self;
    h (W.exc "InvalidStateError" [(W.str (txt ++ cs ": " ++ txt2))]) s
  else
    put "_exception" self exception;
    put "_state" self (W.s "FINISHED");
    after waiters := W.attr "_waiters" self;
    Over W h n waiters () (fun (u2 : Unit) waiter s k =>
      then! W.call "_.add_exception(_)" [waiter, self];
      gives ()) s fun u3 s =>
    after condition2 := W.attr "_condition" self;
    then! W.call "_.notify_all()" [condition2];
    gives ()
theorem futureSetException_only (n : Nat) : Only (fun a s R => FutureSetExceptionIs W n a s (Ret R) (Err R)) (futureSetException W n) := by same_p futureSetException FutureSetExceptionIs []
/-- `Future._get_snapshot`: If `_state == FINISHED`, asked without the lock, `(True, False, _result, _exception)`. Else with `_condition` held: the same if it is FINISHED now, `(True, True, None, None)` if it is CANCELLED or CANCELLED_AND_NOTIFIED, else `(False, False, None, None)`. -/
def FutureGetSnapshotIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after state := W.attr "_state" self;
  after b := W.test "_ == _" [state, (W.s "FINISHED")];
  if b = true then
    after result := W.attr "_result" self;
    after exception := W.attr "_exception" self;
    gives (W.tup [(W.bool true), (W.bool false), result, exception])
  else
    after condition := W.attr "_condition" self;
    WithE W h condition s k fun _ s k h =>
    after state2 := W.attr "_state" self;
    after b2 := W.test "_ == _" [state2, (W.s "FINISHED")];
    if b2 = true then
      after result2 := W.attr "_result" self;
      after exception2 := W.attr "_exception" self;
      gives (W.tup [(W.bool true), (W.bool false), result2, exception2])
    else
      after state3 := W.attr "_state" self;
      after b3 := W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}" [state3];
      if b3 = true then
        gives (W.tup [(W.bool true), (W.bool true), W.none, W.none])
      else
        gives (W.tup [(W.bool false), (W.bool false), W.none, W.none])
theorem futureGetSnapshot_only : Only (fun a s R => FutureGetSnapshotIs W a s (Ret R) (Err R)) (futureGetSnapshot W) := by same_p futureGetSnapshot FutureGetSnapshotIs []
end
end PyLean.CoreLibs.FutMod
