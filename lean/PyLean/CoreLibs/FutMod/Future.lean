import PyLean.CoreLibs.FutMod.Base

/-! Lib/concurrent/futures/_base.py: `Future`, CPython 3.15.2, over the world of steps -/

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

/-- Lib/concurrent/futures/_base.py:309-317 -/
def resultOrCancel : O × Option O → M U O O := fun (fut, timeout') => do
  let timeout := timeout'.getD W.none
  finallyX (do
    W.call "_.result(_)" [fut, timeout]) (do
    do_ W "_.cancel()" [fut]
    return ())
/-- Lib/concurrent/futures/_base.py:323-330 -/
def futureInit : O → M U O O := fun self => do
  let Condition ← W.call "threading.Condition()" []
  W.setattr "_condition" self Condition
  W.setattr "_state" self (W.s "PENDING")
  W.setattr "_result" self W.none
  W.setattr "_exception" self W.none
  let x' ← W.call "[]" []
  W.setattr "_waiters" self x'
  let x'2 ← W.call "[]" []
  W.setattr "_done_callbacks" self x'2
  return W.none
/-- Lib/concurrent/futures/_base.py:332-337 -/
def futureInvokeCallbacks (n : Nat) : O → M U O O := fun self => do
  let done_callbacks ← W.attr "_done_callbacks" self
  let u2 ← (do
    over W n done_callbacks () fun (u : Unit) callback => do
      tryX (do
        do_ W "_(_)" [callback, self]
        return ()) (on W "Exception" fun exc => do
        do_ W "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self]
        return ()))
  return W.none
/-- Lib/concurrent/futures/_base.py:339-357 -/
def futureRepr : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← W.test "_ == _" [state, (W.s "FINISHED")]
    if b = true then do
      let exception ← W.attr "_exception" self
      let b2 ← W.truth exception
      if b2 = true then do
        let class' ← W.attr "__class__" self
        let name ← W.attr "__name__" class'
        let id ← W.call "id(_)" [self]
        let format ← W.call "format(_, '#x')" [id]
        let state2 ← W.attr "_state" self
        let item ← W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state2]
        let exception2 ← W.attr "_exception" self
        let class'2 ← W.attr "__class__" exception2
        let name2 ← W.attr "__name__" class'2
        let txt ← W.text name
        let txt2 ← W.text format
        let txt3 ← W.text item
        let txt4 ← W.text name2
        return (W.str (cs "<" ++ txt ++ cs " at " ++ txt2 ++ cs " state=" ++ txt3 ++ cs " raised " ++ txt4 ++ cs ">"))
      else do
        let class'3 ← W.attr "__class__" self
        let name3 ← W.attr "__name__" class'3
        let id2 ← W.call "id(_)" [self]
        let format2 ← W.call "format(_, '#x')" [id2]
        let state3 ← W.attr "_state" self
        let item2 ← W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state3]
        let result ← W.attr "_result" self
        let class'4 ← W.attr "__class__" result
        let name4 ← W.attr "__name__" class'4
        let txt5 ← W.text name3
        let txt6 ← W.text format2
        let txt7 ← W.text item2
        let txt8 ← W.text name4
        return (W.str (cs "<" ++ txt5 ++ cs " at " ++ txt6 ++ cs " state=" ++ txt7 ++ cs " returned " ++ txt8 ++ cs ">"))
    else do
      let class'5 ← W.attr "__class__" self
      let name5 ← W.attr "__name__" class'5
      let id3 ← W.call "id(_)" [self]
      let format3 ← W.call "format(_, '#x')" [id3]
      let state4 ← W.attr "_state" self
      let item3 ← W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state4]
      let txt9 ← W.text name5
      let txt10 ← W.text format3
      let txt11 ← W.text item3
      return (W.str (cs "<" ++ txt9 ++ cs " at " ++ txt10 ++ cs " state=" ++ txt11 ++ cs ">"))
/-- Lib/concurrent/futures/_base.py:359-376 -/
def futureCancel : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  let left ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← (do
        let b2 ← W.test "_ == _" [state, (W.s "RUNNING")]
        if b2 = true then do
          return true
        else do
          W.test "_ == _" [state, (W.s "FINISHED")])
      if b = true then do
        return (true, (W.bool false))
      else do
        let state2 ← W.attr "_state" self
        let b4 ← (do
          let b5 ← W.test "_ == _" [state2, (W.s "CANCELLED")]
          if b5 = true then do
            return true
          else do
            W.test "_ == _" [state2, (W.s "CANCELLED_AND_NOTIFIED")])
        if b4 = true then do
          return (true, (W.bool true))
        else do
          W.setattr "_state" self (W.s "CANCELLED")
          let condition2 ← W.attr "_condition" self
          do_ W "_.notify_all()" [condition2]
          return (false, W.none))
  if left.1 = true then do
    return left.2
  else do
    do_ W "_._invoke_callbacks()" [self]
    return (W.bool true)
/-- Lib/concurrent/futures/_base.py:378-381 -/
def futureCancelled : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← (do
      let b2 ← W.test "_ == _" [state, (W.s "CANCELLED")]
      if b2 = true then do
        return true
      else do
        W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")])
    return (W.bool b)
/-- Lib/concurrent/futures/_base.py:383-386 -/
def futureRunning : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    W.call "_ == _" [state, (W.s "RUNNING")]
/-- Lib/concurrent/futures/_base.py:388-391 -/
def futureDone : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← (do
      let b2 ← W.test "_ == _" [state, (W.s "CANCELLED")]
      if b2 = true then do
        return true
      else do
        let b3 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
        if b3 = true then do
          return true
        else do
          W.test "_ == _" [state, (W.s "FINISHED")])
    return (W.bool b)
/-- Lib/concurrent/futures/_base.py:393-401 -/
def futureGetResult : O → M U O O := fun self => do
  let exception ← W.attr "_exception" self
  if W.isNone exception = false then do
    let exception2 ← W.attr "_exception" self
    if W.isExc "BaseException" exception2 = true then do
      raise exception2
    else do
      raise (W.exc "TypeError" [W.s "exceptions must derive from BaseException"])
  else do
    W.attr "_result" self
/-- Lib/concurrent/futures/_base.py:403-422 -/
def futureAddDoneCallback : O × O → M U O O := fun (self, fn) => do
  let condition ← W.attr "_condition" self
  let left ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← (do
        let b2 ← W.test "_ == _" [state, (W.s "CANCELLED")]
        if b2 = true then do
          return true
        else do
          let b3 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
          if b3 = true then do
            return true
          else do
            W.test "_ == _" [state, (W.s "FINISHED")])
      if b = false then do
        let done_callbacks ← W.attr "_done_callbacks" self
        do_ W "_.append(_)" [done_callbacks, fn]
        return (true, W.none)
      else do
        return (false, W.none))
  if left.1 = true then do
    return left.2
  else do
    tryX (do
      do_ W "_(_)" [fn, self]
      return W.none) (on W "Exception" fun exc => do
      do_ W "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self]
      return W.none)
/-- Lib/concurrent/futures/_base.py:424-459 -/
def futureResult : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← (do
      let b2 ← W.test "_ == _" [state, (W.s "CANCELLED")]
      if b2 = true then do
        return true
      else do
        W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")])
    if b = true then do
      raise (W.exc "CancelledError" [])
    else do
      let state2 ← W.attr "_state" self
      let b4 ← W.test "_ == _" [state2, (W.s "FINISHED")]
      if b4 = true then do
        W.call "_.__get_result()" [self]
      else do
        let condition2 ← W.attr "_condition" self
        do_ W "_.wait(_)" [condition2, timeout]
        let state3 ← W.attr "_state" self
        let b5 ← (do
          let b6 ← W.test "_ == _" [state3, (W.s "CANCELLED")]
          if b6 = true then do
            return true
          else do
            W.test "_ == _" [state3, (W.s "CANCELLED_AND_NOTIFIED")])
        if b5 = true then do
          raise (W.exc "CancelledError" [])
        else do
          let state4 ← W.attr "_state" self
          let b8 ← W.test "_ == _" [state4, (W.s "FINISHED")]
          if b8 = true then do
            W.call "_.__get_result()" [self]
          else do
            raise (W.exc "TimeoutError" [])
/-- Lib/concurrent/futures/_base.py:461-492 -/
def futureExceptionOf : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← (do
      let b2 ← W.test "_ == _" [state, (W.s "CANCELLED")]
      if b2 = true then do
        return true
      else do
        W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")])
    if b = true then do
      raise (W.exc "CancelledError" [])
    else do
      let state2 ← W.attr "_state" self
      let b4 ← W.test "_ == _" [state2, (W.s "FINISHED")]
      if b4 = true then do
        W.attr "_exception" self
      else do
        let condition2 ← W.attr "_condition" self
        do_ W "_.wait(_)" [condition2, timeout]
        let state3 ← W.attr "_state" self
        let b5 ← (do
          let b6 ← W.test "_ == _" [state3, (W.s "CANCELLED")]
          if b6 = true then do
            return true
          else do
            W.test "_ == _" [state3, (W.s "CANCELLED_AND_NOTIFIED")])
        if b5 = true then do
          raise (W.exc "CancelledError" [])
        else do
          let state4 ← W.attr "_state" self
          let b8 ← W.test "_ == _" [state4, (W.s "FINISHED")]
          if b8 = true then do
            W.attr "_exception" self
          else do
            raise (W.exc "TimeoutError" [])
/-- Lib/concurrent/futures/_base.py:495-534 -/
def futureSetRunningOrNotifyCancel (n : Nat) : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← W.test "_ == _" [state, (W.s "CANCELLED")]
    if b = true then do
      W.setattr "_state" self (W.s "CANCELLED_AND_NOTIFIED")
      let waiters ← W.attr "_waiters" self
      let u2 ← (do
        over W n waiters () fun (u : Unit) waiter => do
          do_ W "_.add_cancelled(_)" [waiter, self]
          return ())
      return (W.bool false)
    else do
      let state2 ← W.attr "_state" self
      let b2 ← W.test "_ == _" [state2, (W.s "PENDING")]
      if b2 = true then do
        W.setattr "_state" self (W.s "RUNNING")
        return (W.bool true)
      else do
        let id ← W.call "id(_)" [self]
        let state3 ← W.attr "_state" self
        do_ W "LOGGER.critical(_, _, _)" [(W.s "Future %s in unexpected state: %s"), id, state3]
        raise (W.exc "RuntimeError" [(W.s "Future in unexpected state")])
/-- Lib/concurrent/futures/_base.py:536-549 -/
def futureSetResult (n : Nat) : O × O → M U O O := fun (self, result) => do
  let condition ← W.attr "_condition" self
  let u ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" [state]
      if b = true then do
        let state2 ← W.attr "_state" self
        let txt ← W.text state2
        let txt2 ← W.repr self
        raise (W.exc "InvalidStateError" [(W.str (txt ++ cs ": " ++ txt2))])
      else do
        W.setattr "_result" self result
        W.setattr "_state" self (W.s "FINISHED")
        let waiters ← W.attr "_waiters" self
        let u3 ← (do
          over W n waiters () fun (u2 : Unit) waiter => do
            do_ W "_.add_result(_)" [waiter, self]
            return ())
        let condition2 ← W.attr "_condition" self
        do_ W "_.notify_all()" [condition2]
        return ())
  do_ W "_._invoke_callbacks()" [self]
  return W.none
/-- Lib/concurrent/futures/_base.py:551-564 -/
def futureSetException (n : Nat) : O × O → M U O O := fun (self, exception) => do
  let condition ← W.attr "_condition" self
  let u ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" [state]
      if b = true then do
        let state2 ← W.attr "_state" self
        let txt ← W.text state2
        let txt2 ← W.repr self
        raise (W.exc "InvalidStateError" [(W.str (txt ++ cs ": " ++ txt2))])
      else do
        W.setattr "_exception" self exception
        W.setattr "_state" self (W.s "FINISHED")
        let waiters ← W.attr "_waiters" self
        let u3 ← (do
          over W n waiters () fun (u2 : Unit) waiter => do
            do_ W "_.add_exception(_)" [waiter, self]
            return ())
        let condition2 ← W.attr "_condition" self
        do_ W "_.notify_all()" [condition2]
        return ())
  do_ W "_._invoke_callbacks()" [self]
  return W.none
/-- Lib/concurrent/futures/_base.py:566-591 -/
def futureGetSnapshot : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  let b ← W.test "_ == _" [state, (W.s "FINISHED")]
  if b = true then do
    let result ← W.attr "_result" self
    let exception ← W.attr "_exception" self
    return (W.tup [(W.bool true), (W.bool false), result, exception])
  else do
    let condition ← W.attr "_condition" self
    withE W condition fun _ => do
      let state2 ← W.attr "_state" self
      let b2 ← W.test "_ == _" [state2, (W.s "FINISHED")]
      if b2 = true then do
        let result2 ← W.attr "_result" self
        let exception2 ← W.attr "_exception" self
        return (W.tup [(W.bool true), (W.bool false), result2, exception2])
      else do
        let state3 ← W.attr "_state" self
        let b3 ← W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}" [state3]
        if b3 = true then do
          return (W.tup [(W.bool true), (W.bool true), W.none, W.none])
        else do
          return (W.tup [(W.bool false), (W.bool false), W.none, W.none])
end
end PyLean.CoreLibs.FutMod
