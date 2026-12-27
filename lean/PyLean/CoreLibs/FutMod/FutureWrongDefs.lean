import PyLean.CoreLibs.FutMod.Future

/-! Functions that one could write in place of those of Future.lean, each with one mistake of meaning. They are refuted in FutureWrong.lean. -/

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

/-- does not cancel the future -/
def resultOrCancel_w1 : O × Option O → M U O O := fun (fut, timeout') => do
  let timeout := timeout'.getD W.none
  W.call "_.result(_)" [fut, timeout]
/-- does not pass the timeout on -/
def resultOrCancel_w2 : O × Option O → M U O O := fun (fut, timeout') => do
  let timeout := timeout'.getD W.none
  finallyX (do
    W.call "_.result()" [fut]) (do
    do_ W "_.cancel()" [fut]
    return ())
/-- starts in the running state -/
def futureInit_w1 : O → M U O O := fun self => do
  let Condition ← W.call "threading.Condition()" []
  W.setattr "_condition" self Condition
  W.setattr "_state" self (W.s "RUNNING")
  W.setattr "_result" self W.none
  W.setattr "_exception" self W.none
  let x' ← W.call "[]" []
  W.setattr "_waiters" self x'
  let x'2 ← W.call "[]" []
  W.setattr "_done_callbacks" self x'2
  return W.none
/-- has no list of callbacks -/
def futureInit_w2 : O → M U O O := fun self => do
  let Condition ← W.call "threading.Condition()" []
  W.setattr "_condition" self Condition
  W.setattr "_state" self (W.s "PENDING")
  W.setattr "_result" self W.none
  W.setattr "_exception" self W.none
  let x' ← W.call "[]" []
  W.setattr "_waiters" self x'
  W.setattr "_done_callbacks" self W.none
  return W.none
/-- lets the exception of a callback out -/
def futureInvokeCallbacks_w1 (n : Nat) : O → M U O O := fun self => do
  let done_callbacks ← W.attr "_done_callbacks" self
  let u2 ← (do
    over W n done_callbacks () fun (u : Unit) callback => do
      tryX (do
        do_ W "_(_)" [callback, self]
        return ()) (on W "Exception" fun exc => do
        raise exc))
  return W.none
/-- does not give the future to the callback -/
def futureInvokeCallbacks_w2 (n : Nat) : O → M U O O := fun self => do
  let done_callbacks ← W.attr "_done_callbacks" self
  let u2 ← (do
    over W n done_callbacks () fun (u : Unit) callback => do
      tryX (do
        do_ W "_()" [callback]
        return ()) (on W "Exception" fun exc => do
        do_ W "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self]
        return ()))
  return W.none
/-- catches KeyboardInterrupt -/
def futureInvokeCallbacks_w3 (n : Nat) : O → M U O O := fun self => do
  let done_callbacks ← W.attr "_done_callbacks" self
  let u2 ← (do
    over W n done_callbacks () fun (u : Unit) callback => do
      tryX (do
        do_ W "_(_)" [callback, self]
        return ()) (onAll fun exc => do
        do_ W "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self]
        return ()))
  return W.none
/-- looks at the result to know if there is an exception -/
def futureRepr_w1 : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← W.test "_ == _" [state, (W.s "FINISHED")]
    if b = true then do
      let result ← W.attr "_result" self
      let b2 ← W.truth result
      if b2 = true then do
        let class' ← W.attr "__class__" self
        let name ← W.attr "__name__" class'
        let id ← W.call "id(_)" [self]
        let format ← W.call "format(_, '#x')" [id]
        let state2 ← W.attr "_state" self
        let item ← W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state2]
        let exception ← W.attr "_exception" self
        let class'2 ← W.attr "__class__" exception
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
        let result2 ← W.attr "_result" self
        let class'4 ← W.attr "__class__" result2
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
/-- shows the result itself -/
def futureRepr_w2 : O → M U O O := fun self => do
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
        let txt5 ← W.text name3
        let txt6 ← W.text format2
        let txt7 ← W.text item2
        let txt8 ← W.text result
        return (W.str (cs "<" ++ txt5 ++ cs " at " ++ txt6 ++ cs " state=" ++ txt7 ++ cs " returned " ++ txt8 ++ cs ">"))
    else do
      let class'4 ← W.attr "__class__" self
      let name4 ← W.attr "__name__" class'4
      let id3 ← W.call "id(_)" [self]
      let format3 ← W.call "format(_, '#x')" [id3]
      let state4 ← W.attr "_state" self
      let item3 ← W.call "_[_]" [(W.glob "_STATE_TO_DESCRIPTION_MAP"), state4]
      let txt9 ← W.text name4
      let txt10 ← W.text format3
      let txt11 ← W.text item3
      return (W.str (cs "<" ++ txt9 ++ cs " at " ++ txt10 ++ cs " state=" ++ txt11 ++ cs ">"))
/-- cancels a running future -/
def futureCancel_w1 : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  let left ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← (do
        W.test "_ == _" [state, (W.s "FINISHED")])
      if b = true then do
        return (true, (W.bool false))
      else do
        let state2 ← W.attr "_state" self
        let b3 ← (do
          let b4 ← W.test "_ == _" [state2, (W.s "CANCELLED")]
          if b4 = true then do
            return true
          else do
            W.test "_ == _" [state2, (W.s "CANCELLED_AND_NOTIFIED")])
        if b3 = true then do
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
/-- does not call the callbacks -/
def futureCancel_w2 : O → M U O O := fun self => do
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
    return (W.bool true)
/-- wakes only one of those who wait -/
def futureCancel_w3 : O → M U O O := fun self => do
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
          do_ W "_.notify()" [condition2]
          return (false, W.none))
  if left.1 = true then do
    return left.2
  else do
    do_ W "_._invoke_callbacks()" [self]
    return (W.bool true)
/-- forgets the state after the notification -/
def futureCancelled_w1 : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← (do
      W.test "_ == _" [state, (W.s "CANCELLED")])
    return (W.bool b)
/-- does not take the lock -/
def futureCancelled_w2 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  let b ← (do
    let b2 ← W.test "_ == _" [state, (W.s "CANCELLED")]
    if b2 = true then do
      return true
    else do
      W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")])
  return (W.bool b)
/-- asks for another state -/
def futureRunning_w1 : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    W.call "_ == _" [state, (W.s "PENDING")]
/-- does not take the lock -/
def futureRunning_w2 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  W.call "_ == _" [state, (W.s "RUNNING")]
/-- is not done when it is cancelled -/
def futureDone_w1 : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← (do
      W.test "_ == _" [state, (W.s "FINISHED")])
    return (W.bool b)
/-- does not take the lock -/
def futureDone_w2 : O → M U O O := fun self => do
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
/-- asks for the truth of the exception -/
def futureGetResult_w1 : O → M U O O := fun self => do
  let exception ← W.attr "_exception" self
  let b ← W.truth exception
  if b = true then do
    let exception2 ← W.attr "_exception" self
    if W.isExc "BaseException" exception2 = true then do
      raise exception2
    else do
      raise (W.exc "TypeError" [W.s "exceptions must derive from BaseException"])
  else do
    W.attr "_result" self
/-- gives the exception as a value -/
def futureGetResult_w2 : O → M U O O := fun self => do
  let exception ← W.attr "_exception" self
  if W.isNone exception = false then do
    W.attr "_exception" self
  else do
    W.attr "_result" self
/-- keeps a callback of a cancelled future that nobody will call -/
def futureAddDoneCallback_w1 : O × O → M U O O := fun (self, fn) => do
  let condition ← W.attr "_condition" self
  let left ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← (do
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
/-- calls the callback at once too when the future is not done -/
def futureAddDoneCallback_w2 : O × O → M U O O := fun (self, fn) => do
  let condition ← W.attr "_condition" self
  let u ← (do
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
        return ()
      else do
        return ())
  tryX (do
    do_ W "_(_)" [fn, self]
    return W.none) (on W "Exception" fun exc => do
    do_ W "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self]
    return W.none)
/-- catches KeyboardInterrupt -/
def futureAddDoneCallback_w3 : O × O → M U O O := fun (self, fn) => do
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
      return W.none) (onAll fun exc => do
      do_ W "LOGGER.exception(_, _)" [(W.s "exception calling callback for %r"), self]
      return W.none)
/-- gives None after the timeout -/
def futureResult_w1 : O × Option O → M U O O := fun (self, timeout') => do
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
            return W.none
/-- does not pass the timeout on -/
def futureResult_w2 : O × Option O → M U O O := fun (self, timeout') => do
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
        do_ W "_.wait()" [condition2]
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
/-- raises after the timeout also if the result is there -/
def futureResult_w3 : O × Option O → M U O O := fun (self, timeout') => do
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
        let wait ← W.call "_.wait(_)" [condition2, timeout]
        let b5 ← W.truth wait
        if b5 = false then do
          raise (W.exc "TimeoutError" [])
        else do
          let state3 ← W.attr "_state" self
          let b6 ← (do
            let b7 ← W.test "_ == _" [state3, (W.s "CANCELLED")]
            if b7 = true then do
              return true
            else do
              W.test "_ == _" [state3, (W.s "CANCELLED_AND_NOTIFIED")])
          if b6 = true then do
            raise (W.exc "CancelledError" [])
          else do
            let state4 ← W.attr "_state" self
            let b9 ← W.test "_ == _" [state4, (W.s "FINISHED")]
            if b9 = true then do
              W.call "_.__get_result()" [self]
            else do
              raise (W.exc "TimeoutError" [])
/-- gives None after the timeout, as if there were no exception -/
def futureExceptionOf_w1 : O × Option O → M U O O := fun (self, timeout') => do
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
            return W.none
/-- does not pass the timeout on -/
def futureExceptionOf_w2 : O × Option O → M U O O := fun (self, timeout') => do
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
        do_ W "_.wait()" [condition2]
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
/-- gives the result -/
def futureExceptionOf_w3 : O × Option O → M U O O := fun (self, timeout') => do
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
        W.attr "_result" self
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
/-- leaves the state CANCELLED -/
def futureSetRunningOrNotifyCancel_w1 (n : Nat) : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← W.test "_ == _" [state, (W.s "CANCELLED")]
    if b = true then do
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
/-- tells no waiter -/
def futureSetRunningOrNotifyCancel_w2 (n : Nat) : O → M U O O := fun self => do
  let condition ← W.attr "_condition" self
  withE W condition fun _ => do
    let state ← W.attr "_state" self
    let b ← W.test "_ == _" [state, (W.s "CANCELLED")]
    if b = true then do
      W.setattr "_state" self (W.s "CANCELLED_AND_NOTIFIED")
      let waiters ← W.attr "_waiters" self
      let u2 ← (do
        over W n waiters () fun (u : Unit) waiter => do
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
/-- gives False for a future that runs already -/
def futureSetRunningOrNotifyCancel_w3 (n : Nat) : O → M U O O := fun self => do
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
        return (W.bool false)
/-- sets the result a second time -/
def futureSetResult_w1 (n : Nat) : O × O → M U O O := fun (self, result) => do
  let condition ← W.attr "_condition" self
  let u ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}" [state]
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
/-- does not call the callbacks -/
def futureSetResult_w2 (n : Nat) : O × O → M U O O := fun (self, result) => do
  let condition ← W.attr "_condition" self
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
      let u2 ← (do
        over W n waiters () fun (u : Unit) waiter => do
          do_ W "_.add_result(_)" [waiter, self]
          return ())
      let condition2 ← W.attr "_condition" self
      do_ W "_.notify_all()" [condition2]
      return W.none
/-- says that it is finished before the result is there, which `_get_snapshot` reads without the lock -/
def futureSetResult_w3 (n : Nat) : O × O → M U O O := fun (self, result) => do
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
        W.setattr "_state" self (W.s "FINISHED")
        W.setattr "_result" self result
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
/-- tells the waiters of an exception -/
def futureSetResult_w4 (n : Nat) : O × O → M U O O := fun (self, result) => do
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
            do_ W "_.add_exception(_)" [waiter, self]
            return ())
        let condition2 ← W.attr "_condition" self
        do_ W "_.notify_all()" [condition2]
        return ())
  do_ W "_._invoke_callbacks()" [self]
  return W.none
/-- sets the exception a second time -/
def futureSetException_w1 (n : Nat) : O × O → M U O O := fun (self, exception) => do
  let condition ← W.attr "_condition" self
  let u ← (do
    withE W condition fun _ => do
      let state ← W.attr "_state" self
      let b ← W.test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}" [state]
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
/-- does not call the callbacks -/
def futureSetException_w2 (n : Nat) : O × O → M U O O := fun (self, exception) => do
  let condition ← W.attr "_condition" self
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
      let u2 ← (do
        over W n waiters () fun (u : Unit) waiter => do
          do_ W "_.add_exception(_)" [waiter, self]
          return ())
      let condition2 ← W.attr "_condition" self
      do_ W "_.notify_all()" [condition2]
      return W.none
/-- tells the waiters of a result -/
def futureSetException_w3 (n : Nat) : O × O → M U O O := fun (self, exception) => do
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
            do_ W "_.add_result(_)" [waiter, self]
            return ())
        let condition2 ← W.attr "_condition" self
        do_ W "_.notify_all()" [condition2]
        return ())
  do_ W "_._invoke_callbacks()" [self]
  return W.none
/-- says that a cancelled future is not done -/
def futureGetSnapshot_w1 : O → M U O O := fun self => do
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
          return (W.tup [(W.bool false), (W.bool true), W.none, W.none])
        else do
          return (W.tup [(W.bool false), (W.bool false), W.none, W.none])
/-- gives the result of a future that is not done -/
def futureGetSnapshot_w2 : O → M U O O := fun self => do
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
          let result3 ← W.attr "_result" self
          return (W.tup [(W.bool false), (W.bool false), result3, W.none])
end
end PyLean.CoreLibs.FutMod
