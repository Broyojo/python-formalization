import PyLean.CoreLibs.ThreadMod.Base

/-! Lib/threading.py: `Semaphore`, `BoundedSemaphore`, `Event` and `Barrier`, CPython 3.15.2, over the world of steps -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/threading.py:466-470 -/
def semaphoreInit : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  let b ← W.test "_ < _" [value, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "semaphore initial value must be >= 0")])
  else do
    let Lock ← W.call "Lock()" []
    let Condition ← W.call "Condition(_)" [Lock]
    W.setattr "_cond" self Condition
    W.setattr "_value" self value
    return W.none
/-- Lib/threading.py:472-475 -/
def semaphoreRepr : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let qualname ← W.attr "__qualname__" cls
  let txt2 ← W.text qualname
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let value ← W.attr "_value" self
  let txt4 ← W.text value
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs ">"))
/-- Lib/threading.py:477-520 -/
def semaphoreAcquire (n : Nat) : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
  let blocking := blocking'.getD (W.bool true)
  let timeout := timeout'.getD W.none
  let b ← (do
    let b2 ← W.truth blocking
    if b2 = false then do
      return (!W.isNone timeout)
    else do
      return false)
  if b = true then do
    raise (W.exc "ValueError" [(W.s "can't specify timeout for non-blocking acquire")])
  else do
    let cond ← W.attr "_cond" self
    withE W cond fun _ => do
      let r2 ← (do
        whileX W (fun (st : O × O) => do
          let value ← W.attr "_value" self
          let b3 ← W.test "_ == _" [value, (W.int 0)]
          if b3 = true then do
            let b4 ← W.truth blocking
            if b4 = false then do
              return (.inr ((st.1, st.2), false))
            else do
              if W.isNone st.1 = false then do
                if W.isNone st.2 = true then do
                  let time ← W.call "_time()" []
                  let endtime ← W.call "_ + _" [time, st.1]
                  let cond2 ← W.attr "_cond" self
                  do_ W "_.wait(_)" [cond2, st.1]
                  return (.inl (st.1, endtime))
                else do
                  let time2 ← W.call "_time()" []
                  let timeout2 ← W.call "_ - _" [st.2, time2]
                  let b5 ← W.test "_ <= _" [timeout2, (W.int 0)]
                  if b5 = true then do
                    return (.inr ((timeout2, st.2), false))
                  else do
                    let cond3 ← W.attr "_cond" self
                    do_ W "_.wait(_)" [cond3, timeout2]
                    return (.inl (timeout2, st.2))
              else do
                let cond4 ← W.attr "_cond" self
                do_ W "_.wait(_)" [cond4, st.1]
                return (.inl (st.1, st.2))
          else do
            return (.inr ((st.1, st.2), true))) n (timeout, W.none))
      if r2.2 = true then do
        let value2 ← W.attr "_value" self
        let val ← W.call "_ -= _" [value2, (W.int 1)]
        W.setattr "_value" self val
        return (W.bool true)
      else do
        return (W.bool false)
/-- Lib/threading.py:524-535 -/
def semaphoreRelease : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let b ← W.test "_ < _" [num, (W.int 1)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be one or more")])
  else do
    let cond ← W.attr "_cond" self
    withE W cond fun _ => do
      let value ← W.attr "_value" self
      let val ← W.call "_ += _" [value, num]
      W.setattr "_value" self val
      let cond2 ← W.attr "_cond" self
      do_ W "_.notify(_)" [cond2, num]
      return W.none
/-- Lib/threading.py:537-538 -/
def semaphoreExit : O × O × O × O → M U O O := fun (self, typ, v, tb) => do
  do_ W "_.release()" [self]
  return W.none
/-- Lib/threading.py:558-560 -/
def boundedSemaphoreInit : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  do_ W "super().__init__(_)" [self, value]
  W.setattr "_initial_value" self value
  return W.none
/-- Lib/threading.py:562-565 -/
def boundedSemaphoreRepr : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let qualname ← W.attr "__qualname__" cls
  let txt2 ← W.text qualname
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let value ← W.attr "_value" self
  let txt4 ← W.text value
  let initial_value ← W.attr "_initial_value" self
  let txt5 ← W.text initial_value
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs "/" ++ txt5 ++ cs ">"))
/-- Lib/threading.py:567-583 -/
def boundedSemaphoreRelease : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let b ← W.test "_ < _" [num, (W.int 1)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be one or more")])
  else do
    let cond ← W.attr "_cond" self
    withE W cond fun _ => do
      let value ← W.attr "_value" self
      let val ← W.call "_ + _" [value, num]
      let initial_value ← W.attr "_initial_value" self
      let b2 ← W.test "_ > _" [val, initial_value]
      if b2 = true then do
        raise (W.exc "ValueError" [(W.s "Semaphore released too many times")])
      else do
        let value2 ← W.attr "_value" self
        let val2 ← W.call "_ += _" [value2, num]
        W.setattr "_value" self val2
        let cond2 ← W.attr "_cond" self
        do_ W "_.notify(_)" [cond2, num]
        return W.none
/-- Lib/threading.py:597-599 -/
def eventInit : O → M U O O := fun self => do
  let Lock ← W.call "Lock()" []
  let Condition ← W.call "Condition(_)" [Lock]
  W.setattr "_cond" self Condition
  W.setattr "_flag" self (W.bool false)
  return W.none
/-- Lib/threading.py:601-604 -/
def eventRepr : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let flag ← W.attr "_flag" self
  let b ← W.truth flag
  let status ← (do
    if b = true then do
      return (W.s "set")
    else do
      return (W.s "unset"))
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let qualname ← W.attr "__qualname__" cls
  let txt2 ← W.text qualname
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let txt4 ← W.text status
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": " ++ txt4 ++ cs ">"))
/-- Lib/threading.py:606-608 -/
def eventAtForkReinit : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  do_ W "_._at_fork_reinit()" [cond]
  return W.none
/-- Lib/threading.py:610-612 -/
def eventIsSet : O → M U O O := fun self => do
  W.attr "_flag" self
/-- Lib/threading.py:614-623 -/
def eventIsSetOld : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isSet() is deprecated, use is_set() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.call "_.is_set()" [self]
/-- Lib/threading.py:625-634 -/
def eventSet : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    W.setattr "_flag" self (W.bool true)
    let cond2 ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond2]
    return W.none
/-- Lib/threading.py:636-644 -/
def eventClear : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    W.setattr "_flag" self (W.bool false)
    return W.none
/-- Lib/threading.py:646-666 -/
def eventWait : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let signaled ← W.attr "_flag" self
    let b ← W.truth signaled
    if b = false then do
      let cond2 ← W.attr "_cond" self
      W.call "_.wait(_)" [cond2, timeout]
    else do
      return signaled
/-- Lib/threading.py:689-705 -/
def barrierInit : O × O × Option O × Option O → M U O O := fun (self, parties, action', timeout') => do
  let action := action'.getD W.none
  let timeout := timeout'.getD W.none
  let b ← W.test "_ < _" [parties, (W.int 1)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "parties must be >= 1")])
  else do
    let Lock ← W.call "Lock()" []
    let Condition ← W.call "Condition(_)" [Lock]
    W.setattr "_cond" self Condition
    W.setattr "_action" self action
    W.setattr "_timeout" self timeout
    W.setattr "_parties" self parties
    W.setattr "_state" self (W.int 0)
    W.setattr "_count" self (W.int 0)
    return W.none
/-- Lib/threading.py:707-712 -/
def barrierRepr : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let broken ← W.attr "broken" self
  let b ← W.truth broken
  if b = true then do
    let module ← W.attr "__module__" cls
    let txt ← W.text module
    let qualname ← W.attr "__qualname__" cls
    let txt2 ← W.text qualname
    let id ← W.call "id(_)" [self]
    let format ← W.call "format(_, '#x')" [id]
    let txt3 ← W.text format
    return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": broken>"))
  else do
    let module2 ← W.attr "__module__" cls
    let txt4 ← W.text module2
    let qualname2 ← W.attr "__qualname__" cls
    let txt5 ← W.text qualname2
    let id2 ← W.call "id(_)" [self]
    let format2 ← W.call "format(_, '#x')" [id2]
    let txt6 ← W.text format2
    let n_waiting ← W.attr "n_waiting" self
    let txt7 ← W.text n_waiting
    let parties ← W.attr "parties" self
    let txt8 ← W.text parties
    return (W.str (cs "<" ++ txt4 ++ cs "." ++ txt5 ++ cs " at " ++ txt6 ++ cs ": waiters=" ++ txt7 ++ cs "/" ++ txt8 ++ cs ">"))
/-- Lib/threading.py:714-740 -/
def barrierWait : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let timeout2 ← (do
    if W.isNone timeout = true then do
      W.attr "_timeout" self
    else do
      return timeout)
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    do_ W "_._enter()" [self]
    let index ← W.attr "_count" self
    let count ← W.attr "_count" self
    let val ← W.call "_ += _" [count, (W.int 1)]
    W.setattr "_count" self val
    finallyX (do
      let val2 ← W.call "_ + _" [index, (W.int 1)]
      let parties ← W.attr "_parties" self
      let b ← W.test "_ == _" [val2, parties]
      let u ← (do
        if b = true then do
          do_ W "_._release()" [self]
          return ()
        else do
          do_ W "_._wait(_)" [self, timeout2]
          return ())
      return index) (do
      let count2 ← W.attr "_count" self
      let val3 ← W.call "_ -= _" [count2, (W.int 1)]
      W.setattr "_count" self val3
      do_ W "_._exit()" [self]
      return ())
/-- Lib/threading.py:744-751 -/
def barrierEnter (n : Nat) : O → M U O O := fun self => do
  let u2 ← (do
    whileX W (fun (u : Unit) => do
      let state ← W.attr "_state" self
      let b ← (do
        let b2 ← W.test "_ == _" [state, (W.int (-1))]
        if b2 = true then do
          return true
        else do
          W.test "_ == _" [state, (W.int 1)])
      if b = true then do
        let cond ← W.attr "_cond" self
        do_ W "_.wait()" [cond]
        return (.inl ())
      else do
        return (.inr ())) n ())
  let state2 ← W.attr "_state" self
  let b4 ← W.test "_ < _" [state2, (W.int 0)]
  if b4 = true then do
    raise (W.exc "BrokenBarrierError" [])
  else do
    let state3 ← W.attr "_state" self
    let b5 ← W.test "_ == _" [state3, (W.int 0)]
    if b5 = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- Lib/threading.py:755-765 -/
def barrierRelease : O → M U O O := fun self => do
  tryX (do
    let action ← W.attr "_action" self
    let b ← W.truth action
    let u ← (do
      if b = true then do
        do_ W "_._action()" [self]
        return ()
      else do
        return ())
    W.setattr "_state" self (W.int 1)
    let cond ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond]
    return W.none) (onAll fun exc => do
    do_ W "_._break()" [self]
    raise exc)
/-- Lib/threading.py:769-776 -/
def barrierWaitIn : O × O → M U O O := fun (self, timeout) => do
  let cond ← W.attr "_cond" self
  let wait_for ← W.call "_.wait_for(_, _)" [cond, (W.clo "lambda" [self]), timeout]
  let b ← W.truth wait_for
  if b = false then do
    do_ W "_._break()" [self]
    raise (W.exc "BrokenBarrierError" [])
  else do
    let state ← W.attr "_state" self
    let b2 ← W.test "_ < _" [state, (W.int 0)]
    if b2 = true then do
      raise (W.exc "BrokenBarrierError" [])
    else do
      let state2 ← W.attr "_state" self
      let b3 ← W.test "_ == _" [state2, (W.int 1)]
      if b3 = false then do
        raise (W.exc "AssertionError" [])
      else do
        return W.none
/-- Lib/threading.py:770 -/
def barrierWaitInLeft : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  W.call "_ != _" [state, (W.int 0)]
/-- Lib/threading.py:780-785 -/
def barrierExit : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  let b ← W.test "_ == _" [count, (W.int 0)]
  if b = true then do
    let state ← W.attr "_state" self
    let b2 ← (do
      let b3 ← W.test "_ == _" [state, (W.int (-1))]
      if b3 = true then do
        return true
      else do
        W.test "_ == _" [state, (W.int 1)])
    if b2 = true then do
      W.setattr "_state" self (W.int 0)
      let cond ← W.attr "_cond" self
      do_ W "_.notify_all()" [cond]
      return W.none
    else do
      return W.none
  else do
    return W.none
/-- Lib/threading.py:787-805 -/
def barrierReset : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let count ← W.attr "_count" self
    let b ← W.test "_ > _" [count, (W.int 0)]
    let u ← (do
      if b = true then do
        let state ← W.attr "_state" self
        let b2 ← W.test "_ == _" [state, (W.int 0)]
        if b2 = true then do
          W.setattr "_state" self (W.int (-1))
          return ()
        else do
          let state2 ← W.attr "_state" self
          let b3 ← W.test "_ == _" [state2, (W.int (-2))]
          if b3 = true then do
            W.setattr "_state" self (W.int (-1))
            return ()
          else do
            return ()
      else do
        W.setattr "_state" self (W.int 0)
        return ())
    let cond2 ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond2]
    return W.none
/-- Lib/threading.py:807-815 -/
def barrierAbort : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    do_ W "_._break()" [self]
    return W.none
/-- Lib/threading.py:817-821 -/
def barrierBreak : O → M U O O := fun self => do
  W.setattr "_state" self (W.int (-2))
  let cond ← W.attr "_cond" self
  do_ W "_.notify_all()" [cond]
  return W.none
/-- Lib/threading.py:823-826 -/
def barrierParties : O → M U O O := fun self => do
  W.attr "_parties" self
/-- Lib/threading.py:828-835 -/
def barrierNWaiting : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  let b ← W.test "_ == _" [state, (W.int 0)]
  if b = true then do
    W.attr "_count" self
  else do
    return (W.int 0)
/-- Lib/threading.py:837-840 -/
def barrierBroken : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  W.call "_ == _" [state, (W.int (-2))]
end
end PyLean.CoreLibs.ThreadMod
