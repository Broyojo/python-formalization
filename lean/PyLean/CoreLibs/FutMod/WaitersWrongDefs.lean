import PyLean.CoreLibs.FutMod.Waiters

/-! Functions that one could write in place of those of Waiters.lean, each with one mistake of meaning. They are refuted in WaitersWrong.lean. -/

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

/-- has no list -/
def waiterInit_w1 : O → M U O O := fun self => do
  let Event ← W.call "threading.Event()" []
  W.setattr "event" self Event
  W.setattr "finished_futures" self W.none
  return W.none
/-- makes a condition in place of an event -/
def waiterInit_w2 : O → M U O O := fun self => do
  let Condition ← W.call "threading.Condition()" []
  W.setattr "event" self Condition
  let x' ← W.call "[]" []
  W.setattr "finished_futures" self x'
  return W.none
/-- forgets the futures before -/
def waiterAddResult_w1 : O × O → M U O O := fun (self, future) => do
  W.setattr "finished_futures" self (W.lst [future])
  return W.none
/-- sets the event, which only the subclasses do -/
def waiterAddResult_w2 : O × O → M U O O := fun (self, future) => do
  let finished_futures ← W.attr "finished_futures" self
  do_ W "_.append(_)" [finished_futures, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- forgets the futures before -/
def waiterAddException_w1 : O × O → M U O O := fun (self, future) => do
  W.setattr "finished_futures" self (W.lst [future])
  return W.none
/-- sets the event, which only the subclasses do -/
def waiterAddException_w2 : O × O → M U O O := fun (self, future) => do
  let finished_futures ← W.attr "finished_futures" self
  do_ W "_.append(_)" [finished_futures, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- forgets the futures before -/
def waiterAddCancelled_w1 : O × O → M U O O := fun (self, future) => do
  W.setattr "finished_futures" self (W.lst [future])
  return W.none
/-- sets the event, which only the subclasses do -/
def waiterAddCancelled_w2 : O × O → M U O O := fun (self, future) => do
  let finished_futures ← W.attr "finished_futures" self
  do_ W "_.append(_)" [finished_futures, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- has no event and no list -/
def asWaiterInit_w1 : O → M U O O := fun self => do
  let Lock ← W.call "threading.Lock()" []
  W.setattr "lock" self Lock
  return W.none
/-- makes a lock that one can take twice -/
def asWaiterInit_w2 : O → M U O O := fun self => do
  do_ W "super(_AsCompletedWaiter, _).__init__()" [self]
  let RLock ← W.call "threading.RLock()" []
  W.setattr "lock" self RLock
  return W.none
/-- does not wake the one who waits -/
def asWaiterAddResult_w1 : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    do_ W "super(_AsCompletedWaiter, _).add_result(_)" [self, future]
    return W.none
/-- adds the future after the lock is free again -/
def asWaiterAddResult_w2 : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  let u ← (do
    withE W lock fun _ => do
      let event ← W.attr "event" self
      do_ W "_.set()" [event]
      return ())
  do_ W "super(_AsCompletedWaiter, _).add_result(_)" [self, future]
  return W.none
/-- does not wake the one who waits -/
def asWaiterAddException_w1 : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    do_ W "super(_AsCompletedWaiter, _).add_exception(_)" [self, future]
    return W.none
/-- adds the future after the lock is free again -/
def asWaiterAddException_w2 : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  let u ← (do
    withE W lock fun _ => do
      let event ← W.attr "event" self
      do_ W "_.set()" [event]
      return ())
  do_ W "super(_AsCompletedWaiter, _).add_exception(_)" [self, future]
  return W.none
/-- does not wake the one who waits -/
def asWaiterAddCancelled_w1 : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    do_ W "super(_AsCompletedWaiter, _).add_cancelled(_)" [self, future]
    return W.none
/-- adds the future after the lock is free again -/
def asWaiterAddCancelled_w2 : O × O → M U O O := fun (self, future) => do
  let lock ← W.attr "lock" self
  let u ← (do
    withE W lock fun _ => do
      let event ← W.attr "event" self
      do_ W "_.set()" [event]
      return ())
  do_ W "super(_AsCompletedWaiter, _).add_cancelled(_)" [self, future]
  return W.none
/-- does not wake the one who waits -/
def firstWaiterAddResult_w1 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_result(_)" [self, future]
  return W.none
/-- wakes the one who waits before the future is in the list -/
def firstWaiterAddResult_w2 : O × O → M U O O := fun (self, future) => do
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  do_ W "super().add_result(_)" [self, future]
  return W.none
/-- does not wake the one who waits -/
def firstWaiterAddException_w1 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_exception(_)" [self, future]
  return W.none
/-- wakes the one who waits before the future is in the list -/
def firstWaiterAddException_w2 : O × O → M U O O := fun (self, future) => do
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  do_ W "super().add_exception(_)" [self, future]
  return W.none
/-- does not wake the one who waits -/
def firstWaiterAddCancelled_w1 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_cancelled(_)" [self, future]
  return W.none
/-- wakes the one who waits before the future is in the list -/
def firstWaiterAddCancelled_w2 : O × O → M U O O := fun (self, future) => do
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  do_ W "super().add_cancelled(_)" [self, future]
  return W.none
/-- has no event and no list -/
def allWaiterInit_w1 : O × O × O → M U O O := fun (self, num_pending_calls, stop_on_exception) => do
  W.setattr "num_pending_calls" self num_pending_calls
  W.setattr "stop_on_exception" self stop_on_exception
  let Lock ← W.call "threading.Lock()" []
  W.setattr "lock" self Lock
  return W.none
/-- never stops at an exception -/
def allWaiterInit_w2 : O × O × O → M U O O := fun (self, num_pending_calls, stop_on_exception) => do
  W.setattr "num_pending_calls" self num_pending_calls
  W.setattr "stop_on_exception" self (W.bool false)
  let Lock ← W.call "threading.Lock()" []
  W.setattr "lock" self Lock
  do_ W "super().__init__()" [self]
  return W.none
/-- wakes the one who waits while futures are pending -/
def allWaiterDecrementPendingCalls_w1 : O → M U O O := fun self => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    let num_pending_calls ← W.attr "num_pending_calls" self
    let val ← W.call "_ -= _" [num_pending_calls, (W.int 1)]
    W.setattr "num_pending_calls" self val
    let num_pending_calls2 ← W.attr "num_pending_calls" self
    let b ← W.truth num_pending_calls2
    if b = true then do
      let event ← W.attr "event" self
      do_ W "_.set()" [event]
      return W.none
    else do
      return W.none
/-- does not count -/
def allWaiterDecrementPendingCalls_w2 : O → M U O O := fun self => do
  let lock ← W.attr "lock" self
  withE W lock fun _ => do
    let num_pending_calls ← W.attr "num_pending_calls" self
    let b ← W.truth num_pending_calls
    if b = false then do
      let event ← W.attr "event" self
      do_ W "_.set()" [event]
      return W.none
    else do
      return W.none
/-- wakes the one who waits at the first result -/
def allWaiterAddResult_w1 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_result(_)" [self, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- does not add the future -/
def allWaiterAddResult_w2 : O × O → M U O O := fun (self, future) => do
  do_ W "_._decrement_pending_calls()" [self]
  return W.none
/-- stops at an exception if it was told not to -/
def allWaiterAddException_w1 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_exception(_)" [self, future]
  let stop_on_exception ← W.attr "stop_on_exception" self
  let b ← W.truth stop_on_exception
  if b = false then do
    let event ← W.attr "event" self
    do_ W "_.set()" [event]
    return W.none
  else do
    do_ W "_._decrement_pending_calls()" [self]
    return W.none
/-- never stops at an exception -/
def allWaiterAddException_w2 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_exception(_)" [self, future]
  let stop_on_exception ← W.attr "stop_on_exception" self
  let b ← W.truth stop_on_exception
  if b = true then do
    do_ W "_._decrement_pending_calls()" [self]
    return W.none
  else do
    do_ W "_._decrement_pending_calls()" [self]
    return W.none
/-- wakes the one who waits at the first cancelled future -/
def allWaiterAddCancelled_w1 : O × O → M U O O := fun (self, future) => do
  do_ W "super().add_cancelled(_)" [self, future]
  let event ← W.attr "event" self
  do_ W "_.set()" [event]
  return W.none
/-- does not add the future -/
def allWaiterAddCancelled_w2 : O × O → M U O O := fun (self, future) => do
  do_ W "_._decrement_pending_calls()" [self]
  return W.none
/-- keeps the order that it was given, so that two of them can block each other -/
def acquireFuturesInit_w1 : O × O → M U O O := fun (self, futures) => do
  let list ← W.call "list(_)" [futures]
  W.setattr "futures" self list
  return W.none
/-- sorts by another number -/
def acquireFuturesInit_w2 : O × O → M U O O := fun (self, futures) => do
  let sorted ← W.call "sorted(_, key=_)" [futures, (W.glob "hash")]
  W.setattr "futures" self sorted
  return W.none
/-- releases the conditions -/
def acquireFuturesEnter_w1 (n : Nat) : O → M U O O := fun self => do
  let futures ← W.attr "futures" self
  let u2 ← (do
    over W n futures () fun (u : Unit) future => do
      let condition ← W.attr "_condition" future
      do_ W "_.release()" [condition]
      return ())
  return W.none
/-- takes the conditions in the other order -/
def acquireFuturesEnter_w2 (n : Nat) : O → M U O O := fun self => do
  let futures ← W.attr "futures" self
  let reversed ← W.call "reversed(_)" [futures]
  let u2 ← (do
    over W n reversed () fun (u : Unit) future => do
      let condition ← W.attr "_condition" future
      do_ W "_.acquire()" [condition]
      return ())
  return W.none
/-- acquires again -/
def acquireFuturesExit_w1 (n : Nat) : O × O → M U O O := fun (self, args) => do
  let futures ← W.attr "futures" self
  let u2 ← (do
    over W n futures () fun (u : Unit) future => do
      let condition ← W.attr "_condition" future
      do_ W "_.acquire()" [condition]
      return ())
  return W.none
/-- releases nothing if there are arguments -/
def acquireFuturesExit_w2 (n : Nat) : O × O → M U O O := fun (self, args) => do
  let b ← W.truth args
  if b = false then do
    let futures ← W.attr "futures" self
    let u2 ← (do
      over W n futures () fun (u : Unit) future => do
        let condition ← W.attr "_condition" future
        do_ W "_.release()" [condition]
        return ())
    return W.none
  else do
    return W.none
/-- does not stop at an exception for FIRST_EXCEPTION -/
def createAndInstallWaiters_w1 (n : Nat) : O × O → M U O O := fun (fs, return_when) => do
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
          let waiter3 ← W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool false)]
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
/-- counts the cancelled futures as pending -/
def createAndInstallWaiters_w2 (n : Nat) : O × O → M U O O := fun (fs, return_when) => do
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
              W.test "_ == _" [state, (W.s "FINISHED")])
            return (l' ++ [(W.bool !b3)]))
        let pending_count ← W.call "sum(_)" [(W.lst items)]
        let b5 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
        if b5 = true then do
          let waiter3 ← W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool true)]
          return (W.none, waiter3)
        else do
          let b6 ← W.test "_ == _" [return_when, (W.s "ALL_COMPLETED")]
          if b6 = true then do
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
/-- tells no future of the waiter -/
def createAndInstallWaiters_w3 (n : Nat) : O × O → M U O O := fun (fs, return_when) => do
  let b ← W.test "_ == _" [return_when, (W.s "_AS_COMPLETED")]
  let waiter ← (do
    if b = true then do
      W.call "_AsCompletedWaiter()" []
    else do
      let b2 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
      if b2 = true then do
        W.call "_FirstCompletedWaiter()" []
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
          W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool true)]
        else do
          let b7 ← W.test "_ == _" [return_when, (W.s "ALL_COMPLETED")]
          if b7 = true then do
            W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool false)]
          else do
            let val ← W.call "_ % _" [(W.s "Invalid return condition: %r"), return_when]
            raise (W.exc "ValueError" [val]))
  let u2 ← (do
    over W n fs () fun (u : Unit) f2 => do
      return ())
  return waiter
/-- removes another future than it yields -/
def yieldFinishedFutures_w1 (n : Nat) : O × O × O → M U O O := fun (fs, waiter, ref_collect) => do
  let u5 ← (do
    whileX W (fun (u : Unit) => do
      let b ← W.truth fs
      if b = true then do
        let f ← W.call "_[_]" [fs, (W.int 0)]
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
/-- leaves the future in the sets -/
def yieldFinishedFutures_w2 (n : Nat) : O × O × O → M U O O := fun (fs, waiter, ref_collect) => do
  let u5 ← (do
    whileX W (fun (u : Unit) => do
      let b ← W.truth fs
      if b = true then do
        let f ← W.call "_[_]" [fs, (W.int (-1))]
        let u3 ← (do
          over W n ref_collect () fun (u2 : Unit) futures_set => do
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
/-- leaves the waiter in the future -/
def yieldFinishedFutures_w3 (n : Nat) : O × O × O → M U O O := fun (fs, waiter, ref_collect) => do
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
            return ())
        let pop ← W.call "_.pop()" [fs]
        do_ W "yield _" [pop]
        return (.inl ())
      else do
        return (.inr ())) n ())
  return W.none
end
end PyLean.CoreLibs.FutMod
