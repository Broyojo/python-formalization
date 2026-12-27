import PyLean.CoreLibs.FutMod.Base

/-! Lib/concurrent/futures/_base.py: the waiters and `_AcquireFutures`, CPython 3.15.2, over the world of steps -/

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

/-- Lib/concurrent/futures/_base.py:55-57 -/
def waiterInit : O → M U O O := fun self => do
  let Event ← W.call "threading.Event()" []
  W.setattr "event" self Event
  let x' ← W.call "[]" []
  W.setattr "finished_futures" self x'
  return W.none
/-- Lib/concurrent/futures/_base.py:59-60 -/
def waiterAddResult : O × O → M U O O := fun (self, future) => do
  let finished_futures ← W.attr "finished_futures" self
  do_ W "_.append(_)" [finished_futures, future]
  return W.none
/-- Lib/concurrent/futures/_base.py:62-63 -/
def waiterAddException : O × O → M U O O := fun (self, future) => do
  let finished_futures ← W.attr "finished_futures" self
  do_ W "_.append(_)" [finished_futures, future]
  return W.none
/-- Lib/concurrent/futures/_base.py:65-66 -/
def waiterAddCancelled : O × O → M U O O := fun (self, future) => do
  let finished_futures ← W.attr "finished_futures" self
  do_ W "_.append(_)" [finished_futures, future]
  return W.none
/-- Lib/concurrent/futures/_base.py:71-73 -/
def asWaiterInit : O → M U O O := fun self => do
  do_ W "super(_AsCompletedWaiter, _).__init__()" [self]
  let Lock ← W.call "threading.Lock()" []
  W.setattr "lock" self Lock
  return W.none
/-- Lib/concurrent/futures/_base.py:75-78 -/
def asWaiterAddResult : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    do_ W "super(_AsCompletedWaiter, _).add_result(_)" [self, future]
    let event ← W.attr "event" self
    do_ W "_.set()" [event]
    return W.none
/-- Lib/concurrent/futures/_base.py:80-83 -/
def asWaiterAddException : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    do_ W "super(_AsCompletedWaiter, _).add_exception(_)" [self, future]
    let event ← W.attr "event" self
    do_ W "_.set()" [event]
    return W.none
/-- Lib/concurrent/futures/_base.py:85-88 -/
def asWaiterAddCancelled : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    do_ W "super(_AsCompletedWaiter, _).add_cancelled(_)" [self, future]
    let event ← W.attr "event" self
    do_ W "_.set()" [event]
    return W.none
/-- Lib/concurrent/futures/_base.py:93-95 -/
def firstWaiterAddResult : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_result(_)" [self, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- Lib/concurrent/futures/_base.py:97-99 -/
def firstWaiterAddException : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_exception(_)" [self, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- Lib/concurrent/futures/_base.py:101-103 -/
def firstWaiterAddCancelled : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_cancelled(_)" [self, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- Lib/concurrent/futures/_base.py:108-112 -/
def allWaiterInit : O × O × O → M U O O := fun (self, num_pending_calls, stop_on_exception) => do
  W.setattr "num_pending_calls" self num_pending_calls
  W.setattr "stop_on_exception" self stop_on_exception
  let Lock ← W.call "threading.Lock()" []
  W.setattr "lock" self Lock
  do_ W "super().__init__()" [self]
  return W.none
/-- Lib/concurrent/futures/_base.py:114-118 -/
def allWaiterDecrementPendingCalls : O → M U O O := fun self => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    let num_pending_calls ← W.attr "num_pending_calls" self
    let val ← W.call "_ -= _" [num_pending_calls, (W.int 1)]
    W.setattr "num_pending_calls" self val
    let num_pending_calls2 ← W.attr "num_pending_calls" self
    let b ← W.truth num_pending_calls2
    if b = false then do
      let event ← W.attr "event" self
      do_ W "_.set()" [event]
      return W.none
    else do
      return W.none
/-- Lib/concurrent/futures/_base.py:120-122 -/
def allWaiterAddResult : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_result(_)" [self, future]
  do_ W "_._decrement_pending_calls()" [self]
  return W.none
/-- Lib/concurrent/futures/_base.py:124-129 -/
def allWaiterAddException : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_exception(_)" [self, future]
  let stop_on_exception ← W.attr "stop_on_exception" self
  let b ← W.truth stop_on_exception
  if b = true then do
    let event ← W.attr "event" self
    do_ W "_.set()" [event]
    return W.none
  else do
    do_ W "_._decrement_pending_calls()" [self]
    return W.none
/-- Lib/concurrent/futures/_base.py:131-133 -/
def allWaiterAddCancelled : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_cancelled(_)" [self, future]
  do_ W "_._decrement_pending_calls()" [self]
  return W.none
/-- Lib/concurrent/futures/_base.py:138-139 -/
def acquireFuturesInit : O × O → M U O O := fun (self, futures) => do
  let sorted ← W.call "sorted(_, key=_)" [futures, (W.glob "id")]
  W.setattr "futures" self sorted
  return W.none
/-- Lib/concurrent/futures/_base.py:141-143 -/
def acquireFuturesEnter (n : Nat) : O → M U O O := fun self => do
  let futures ← W.attr "futures" self
  let u2 ← (do
    over W n futures () fun (u : Unit) future => do
      let condition ← W.attr "_condition" future
      do_ W "_.acquire()" [condition]
      return ())
  return W.none
/-- Lib/concurrent/futures/_base.py:145-147 -/
def acquireFuturesExit (n : Nat) : O × O → M U O O := fun (self, args) => do
  let futures ← W.attr "futures" self
  let u2 ← (do
    over W n futures () fun (u : Unit) future => do
      let condition ← W.attr "_condition" future
      do_ W "_.release()" [condition]
      return ())
  return W.none
/-- Lib/concurrent/futures/_base.py:149-168 -/
def createAndInstallWaiters (n : Nat) : O × O → M U O O := fun (fs, return_when) => do
  let b ← W.test "_ == _" [return_when, (W.s "_AS_COMPLETED")]
  let st ← (do
    if b = true then do
      let waiter ← W.call "_AsCompletedWaiter()" []
      return (W.none, waiter)
    else do
      let b2 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
      if b2 = true then do
        let waiter2 ← W.call "_FirstCompletedWaiter()" []
        return (W.none, waiter2)
      else do
        let items ← (do
          over W n fs [] fun (l' : List O) f => do
            let state ← W.attr "_state" f
            let b3 ← (do
              let b4 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
              if b4 = true then do
                return true
              else do
                W.test "_ == _" [state, (W.s "FINISHED")])
            return (l' ++ [(W.bool !b3)]))
        let pending_count ← W.call "sum(_)" [(W.lst items)]
        let b6 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
        if b6 = true then do
          let waiter3 ← W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool true)]
          return (W.none, waiter3)
        else do
          let b7 ← W.test "_ == _" [return_when, (W.s "ALL_COMPLETED")]
          if b7 = true then do
            let waiter4 ← W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool false)]
            return (W.none, waiter4)
          else do
            let val ← W.call "_ % _" [(W.s "Invalid return condition: %r"), return_when]
            raise (W.exc "ValueError" [val]))
  let u2 ← (do
    over W n fs () fun (u : Unit) f2 => do
      let waiters ← W.attr "_waiters" f2
      do_ W "_.append(_)" [waiters, st.2]
      return ())
  return st.2
/-- Lib/concurrent/futures/_base.py:171-190 -/
def yieldFinishedFutures (n : Nat) : O × O × O → M U O O := fun (fs, waiter, ref_collect) => do
  let u5 ← (do
    whileX W (fun (u : Unit) => do
      let b ← W.truth fs
      if b = true then do
        let f ← W.call "_[_]" [fs, (W.int (-1))]
        let u3 ← (do
          over W n ref_collect () fun (u2 : Unit) futures_set => do
            do_ W "_.remove(_)" [futures_set, f]
            return ())
        let condition ← W.attr "_condition" f
        let u4 ← (do
          withE W condition fun _ => do
            let waiters ← W.attr "_waiters" f
            do_ W "_.remove(_)" [waiters, waiter]
            return ())
        let pop ← W.call "_.pop()" [fs]
        do_ W "yield _" [pop]
        return (.inl ())
      else do
        return (.inr ())) n ())
  return W.none
end
end PyLean.CoreLibs.FutMod
