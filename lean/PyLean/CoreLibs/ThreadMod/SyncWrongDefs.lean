import PyLean.CoreLibs.ThreadMod.Sync

/-! Functions that one could write in place of those of Sync.lean, each with one mistake of meaning. They are refuted in SyncWrong.lean. -/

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

/-- refuses 0 -/
def semaphoreInit_w1 : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  let b ← W.test "_ <= _" [value, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "semaphore initial value must be >= 0")])
  else do
    let Lock ← W.call "Lock()" []
    let Condition ← W.call "Condition(_)" [Lock]
    W.setattr "_cond" self Condition
    W.setattr "_value" self value
    return W.none
/-- has a lock that one can take twice -/
def semaphoreInit_w2 : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  let b ← W.test "_ < _" [value, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "semaphore initial value must be >= 0")])
  else do
    let Condition ← W.call "Condition()" []
    W.setattr "_cond" self Condition
    W.setattr "_value" self value
    return W.none
/-- forgets the value -/
def semaphoreInit_w3 : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  let b ← W.test "_ < _" [value, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "semaphore initial value must be >= 0")])
  else do
    let Lock ← W.call "Lock()" []
    let Condition ← W.call "Condition(_)" [Lock]
    W.setattr "_cond" self Condition
    W.setattr "_value" self (W.int 1)
    return W.none
/-- shows the condition -/
def semaphoreRepr_w1 : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let qualname ← W.attr "__qualname__" cls
  let txt2 ← W.text qualname
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let cond ← W.attr "_cond" self
  let txt4 ← W.text cond
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs ">"))
/-- shows the short name of the class -/
def semaphoreRepr_w2 : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let name ← W.attr "__name__" cls
  let txt2 ← W.text name
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let value ← W.attr "_value" self
  let txt4 ← W.text value
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs ">"))
/-- lets in any number -/
def semaphoreAcquire_w1 (n : Nat) : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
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
        return (W.bool true)
      else do
        return (W.bool false)
/-- waits once more with a timeout of 0 -/
def semaphoreAcquire_w2 (n : Nat) : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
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
                  let b5 ← W.test "_ < _" [timeout2, (W.int 0)]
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
/-- gives up when the wait says so, though the value may be there -/
def semaphoreAcquire_w3 (n : Nat) : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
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
                  let wait ← W.call "_.wait(_)" [cond2, st.1]
                  let b5 ← W.truth wait
                  if b5 = false then do
                    return (.inr ((st.1, endtime), false))
                  else do
                    return (.inl (st.1, endtime))
                else do
                  let time2 ← W.call "_time()" []
                  let timeout2 ← W.call "_ - _" [st.2, time2]
                  let b6 ← W.test "_ <= _" [timeout2, (W.int 0)]
                  if b6 = true then do
                    return (.inr ((timeout2, st.2), false))
                  else do
                    let cond3 ← W.attr "_cond" self
                    let wait2 ← W.call "_.wait(_)" [cond3, timeout2]
                    let b7 ← W.truth wait2
                    if b7 = false then do
                      return (.inr ((timeout2, st.2), false))
                    else do
                      return (.inl (timeout2, st.2))
              else do
                let cond4 ← W.attr "_cond" self
                let wait3 ← W.call "_.wait(_)" [cond4, st.1]
                let b8 ← W.truth wait3
                if b8 = false then do
                  return (.inr ((st.1, st.2), false))
                else do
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
/-- takes a timeout of 0 for none -/
def semaphoreAcquire_w4 (n : Nat) : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
  let blocking := blocking'.getD (W.bool true)
  let timeout := timeout'.getD W.none
  let b ← (do
    let b2 ← W.truth blocking
    if b2 = false then do
      W.truth timeout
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
          let b4 ← W.test "_ == _" [value, (W.int 0)]
          if b4 = true then do
            let b5 ← W.truth blocking
            if b5 = false then do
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
                  let b6 ← W.test "_ <= _" [timeout2, (W.int 0)]
                  if b6 = true then do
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
/-- wakes one for several -/
def semaphoreRelease_w1 : O × Option O → M U O O := fun (self, num') => do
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
      do_ W "_.notify()" [cond2]
      return W.none
/-- adds one for several -/
def semaphoreRelease_w2 : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let b ← W.test "_ < _" [num, (W.int 1)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be one or more")])
  else do
    let cond ← W.attr "_cond" self
    withE W cond fun _ => do
      let value ← W.attr "_value" self
      let val ← W.call "_ += _" [value, (W.int 1)]
      W.setattr "_value" self val
      let cond2 ← W.attr "_cond" self
      do_ W "_.notify(_)" [cond2, num]
      return W.none
/-- takes 0 -/
def semaphoreRelease_w3 : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let b ← W.test "_ < _" [num, (W.int 0)]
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
/-- keeps its place after an exception -/
def semaphoreExit_w1 : O × O × O × O → M U O O := fun (self, typ, v, tb) => do
  if W.isNone typ = true then do
    do_ W "_.release()" [self]
    return W.none
  else do
    return W.none
/-- gives what release gives, which could hide the exception -/
def semaphoreExit_w2 : O × O × O × O → M U O O := fun (self, typ, v, tb) => do
  W.call "_.release()" [self]
/-- forgets the bound -/
def boundedSemaphoreInit_w1 : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  do_ W "super().__init__(_)" [self, value]
  W.setattr "_initial_value" self (W.int 1)
  return W.none
/-- starts with 0 -/
def boundedSemaphoreInit_w2 : O × Option O → M U O O := fun (self, value') => do
  let value := value'.getD (W.int 1)
  do_ W "super().__init__(_)" [self, (W.int 0)]
  W.setattr "_initial_value" self value
  return W.none
/-- turns the numbers round -/
def boundedSemaphoreRepr_w1 : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let qualname ← W.attr "__qualname__" cls
  let txt2 ← W.text qualname
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let initial_value ← W.attr "_initial_value" self
  let txt4 ← W.text initial_value
  let value ← W.attr "_value" self
  let txt5 ← W.text value
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs "/" ++ txt5 ++ cs ">"))
/-- leaves the bound out -/
def boundedSemaphoreRepr_w2 : O → M U O O := fun self => do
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
/-- looks only at the old value -/
def boundedSemaphoreRelease_w1 : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let b ← W.test "_ < _" [num, (W.int 1)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be one or more")])
  else do
    let cond ← W.attr "_cond" self
    withE W cond fun _ => do
      let value ← W.attr "_value" self
      let initial_value ← W.attr "_initial_value" self
      let b2 ← W.test "_ >= _" [value, initial_value]
      if b2 = true then do
        raise (W.exc "ValueError" [(W.s "Semaphore released too many times")])
      else do
        let value2 ← W.attr "_value" self
        let val ← W.call "_ += _" [value2, num]
        W.setattr "_value" self val
        let cond2 ← W.attr "_cond" self
        do_ W "_.notify(_)" [cond2, num]
        return W.none
/-- wakes one for several -/
def boundedSemaphoreRelease_w2 : O × Option O → M U O O := fun (self, num') => do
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
        do_ W "_.notify()" [cond2]
        return W.none
/-- does not come back to the first value -/
def boundedSemaphoreRelease_w3 : O × Option O → M U O O := fun (self, num') => do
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
      let b2 ← W.test "_ >= _" [val, initial_value]
      if b2 = true then do
        raise (W.exc "ValueError" [(W.s "Semaphore released too many times")])
      else do
        let value2 ← W.attr "_value" self
        let val2 ← W.call "_ += _" [value2, num]
        W.setattr "_value" self val2
        let cond2 ← W.attr "_cond" self
        do_ W "_.notify(_)" [cond2, num]
        return W.none
/-- starts set -/
def eventInit_w1 : O → M U O O := fun self => do
  let Lock ← W.call "Lock()" []
  let Condition ← W.call "Condition(_)" [Lock]
  W.setattr "_cond" self Condition
  W.setattr "_flag" self (W.bool true)
  return W.none
/-- has a lock that one can take twice -/
def eventInit_w2 : O → M U O O := fun self => do
  let Condition ← W.call "Condition()" []
  W.setattr "_cond" self Condition
  W.setattr "_flag" self (W.bool false)
  return W.none
/-- says the opposite -/
def eventRepr_w1 : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let flag ← W.attr "_flag" self
  let b ← W.truth flag
  let status ← (do
    if b = true then do
      return (W.s "unset")
    else do
      return (W.s "set"))
  let module ← W.attr "__module__" cls
  let txt ← W.text module
  let qualname ← W.attr "__qualname__" cls
  let txt2 ← W.text qualname
  let id ← W.call "id(_)" [self]
  let format ← W.call "format(_, '#x')" [id]
  let txt3 ← W.text format
  let txt4 ← W.text status
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": " ++ txt4 ++ cs ">"))
/-- shows the flag -/
def eventRepr_w2 : O → M U O O := fun self => do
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
  let flag2 ← W.attr "_flag" self
  let txt4 ← W.text flag2
  return (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": " ++ txt4 ++ cs ">"))
/-- clears the flag -/
def eventAtForkReinit_w1 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  do_ W "_._at_fork_reinit()" [cond]
  W.setattr "_flag" self (W.bool false)
  return W.none
/-- keeps the waiters -/
def eventAtForkReinit_w2 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  let lock ← W.attr "_lock" cond
  do_ W "_._at_fork_reinit()" [lock]
  return W.none
/-- takes the lock -/
def eventIsSet_w1 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    W.attr "_flag" self
/-- always says True -/
def eventIsSet_w2 : O → M U O O := fun self => do
  return (W.bool true)
/-- does not ask a subclass -/
def eventIsSetOld_w1 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isSet() is deprecated, use is_set() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  W.attr "_flag" self
/-- gives None -/
def eventIsSetOld_w2 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isSet() is deprecated, use is_set() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  do_ W "_.is_set()" [self]
  return W.none
/-- wakes one -/
def eventSet_w1 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    W.setattr "_flag" self (W.bool true)
    let cond2 ← W.attr "_cond" self
    do_ W "_.notify()" [cond2]
    return W.none
/-- wakes without the flag -/
def eventSet_w2 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let cond2 ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond2]
    return W.none
/-- wakes all -/
def eventClear_w1 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    W.setattr "_flag" self (W.bool false)
    let cond2 ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond2]
    return W.none
/-- does not take the lock -/
def eventClear_w2 : O → M U O O := fun self => do
  W.setattr "_flag" self (W.bool false)
  return W.none
/-- does not pass the timeout on -/
def eventWait_w1 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let signaled ← W.attr "_flag" self
    let b ← W.truth signaled
    if b = false then do
      let cond2 ← W.attr "_cond" self
      W.call "_.wait()" [cond2]
    else do
      return signaled
/-- looks at the flag again, which may be cleared by then -/
def eventWait_w2 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let signaled ← W.attr "_flag" self
    let b ← W.truth signaled
    if b = false then do
      let cond2 ← W.attr "_cond" self
      do_ W "_.wait(_)" [cond2, timeout]
      W.attr "_flag" self
    else do
      return signaled
/-- waits though the flag is set -/
def eventWait_w3 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let signaled ← W.attr "_flag" self
    if true = true then do
      let cond2 ← W.attr "_cond" self
      W.call "_.wait(_)" [cond2, timeout]
    else do
      return signaled
/-- takes 0 -/
def barrierInit_w1 : O × O × Option O × Option O → M U O O := fun (self, parties, action', timeout') => do
  let action := action'.getD W.none
  let timeout := timeout'.getD W.none
  let b ← W.test "_ < _" [parties, (W.int 0)]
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
/-- forgets the timeout -/
def barrierInit_w2 : O × O × Option O × Option O → M U O O := fun (self, parties, action', timeout') => do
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
    W.setattr "_timeout" self W.none
    W.setattr "_parties" self parties
    W.setattr "_state" self (W.int 0)
    W.setattr "_count" self (W.int 0)
    return W.none
/-- starts while it lets threads out -/
def barrierInit_w3 : O × O × Option O × Option O → M U O O := fun (self, parties, action', timeout') => do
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
    W.setattr "_state" self (W.int 1)
    W.setattr "_count" self (W.int 0)
    return W.none
/-- says the opposite -/
def barrierRepr_w1 : O → M U O O := fun self => do
  let cls ← W.attr "__class__" self
  let broken ← W.attr "broken" self
  let b ← W.truth broken
  if b = false then do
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
/-- counts the threads that go out too -/
def barrierRepr_w2 : O → M U O O := fun self => do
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
    let count ← W.attr "_count" self
    let txt7 ← W.text count
    let parties ← W.attr "parties" self
    let txt8 ← W.text parties
    return (W.str (cs "<" ++ txt4 ++ cs "." ++ txt5 ++ cs " at " ++ txt6 ++ cs ": waiters=" ++ txt7 ++ cs "/" ++ txt8 ++ cs ">"))
/-- takes 0 for no timeout -/
def barrierWait_w1 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let b ← W.truth timeout
  let timeout2 ← (do
    if b = false then do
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
      let b2 ← W.test "_ == _" [val2, parties]
      let u ← (do
        if b2 = true then do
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
/-- waits for one more -/
def barrierWait_w2 : O × Option O → M U O O := fun (self, timeout') => do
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
      let parties ← W.attr "_parties" self
      let b ← W.test "_ == _" [index, parties]
      let u ← (do
        if b = true then do
          do_ W "_._release()" [self]
          return ()
        else do
          do_ W "_._wait(_)" [self, timeout2]
          return ())
      return index) (do
      let count2 ← W.attr "_count" self
      let val2 ← W.call "_ -= _" [count2, (W.int 1)]
      W.setattr "_count" self val2
      do_ W "_._exit()" [self]
      return ())
/-- gives the count, which others change -/
def barrierWait_w3 : O × Option O → M U O O := fun (self, timeout') => do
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
      W.attr "_count" self) (do
      let count3 ← W.attr "_count" self
      let val3 ← W.call "_ -= _" [count3, (W.int 1)]
      W.setattr "_count" self val3
      do_ W "_._exit()" [self]
      return ())
/-- never opens the barrier again -/
def barrierWait_w4 : O × Option O → M U O O := fun (self, timeout') => do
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
      return ())
/-- waits at a broken barrier -/
def barrierEnter_w1 (n : Nat) : O → M U O O := fun self => do
  let u2 ← (do
    whileX W (fun (u : Unit) => do
      let state ← W.attr "_state" self
      let b ← (do
        let b2 ← W.test "_ == _" [state, (W.int (-1))]
        if b2 = true then do
          return true
        else do
          let b3 ← W.test "_ == _" [state, (W.int 1)]
          if b3 = true then do
            return true
          else do
            W.test "_ == _" [state, (W.int (-2))])
      if b = true then do
        let cond ← W.attr "_cond" self
        do_ W "_.wait()" [cond]
        return (.inl ())
      else do
        return (.inr ())) n ())
  let state2 ← W.attr "_state" self
  let b5 ← W.test "_ < _" [state2, (W.int 0)]
  if b5 = true then do
    raise (W.exc "BrokenBarrierError" [])
  else do
    let state3 ← W.attr "_state" self
    let b6 ← W.test "_ == _" [state3, (W.int 0)]
    if b6 = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- takes a barrier that is being reset for a broken one -/
def barrierEnter_w2 (n : Nat) : O → M U O O := fun self => do
  let u2 ← (do
    whileX W (fun (u : Unit) => do
      let state ← W.attr "_state" self
      let b ← (do
        W.test "_ == _" [state, (W.int 1)])
      if b = true then do
        let cond ← W.attr "_cond" self
        do_ W "_.wait()" [cond]
        return (.inl ())
      else do
        return (.inr ())) n ())
  let state2 ← W.attr "_state" self
  let b3 ← W.test "_ < _" [state2, (W.int 0)]
  if b3 = true then do
    raise (W.exc "BrokenBarrierError" [])
  else do
    let state3 ← W.attr "_state" self
    let b4 ← W.test "_ == _" [state3, (W.int 0)]
    if b4 = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- raises another class -/
def barrierEnter_w3 (n : Nat) : O → M U O O := fun self => do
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
    raise (W.exc "RuntimeError" [])
  else do
    let state3 ← W.attr "_state" self
    let b5 ← W.test "_ == _" [state3, (W.int 0)]
    if b5 = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- does not call the action -/
def barrierRelease_w1 : O → M U O O := fun self => do
  tryX (do
    let action ← W.attr "_action" self
    let b ← W.truth action
    let u ← (do
      if b = true then do
        return ()
      else do
        return ())
    W.setattr "_state" self (W.int 1)
    let cond ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond]
    return W.none) (onAll fun exc => do
    do_ W "_._break()" [self]
    raise exc)
/-- leaves the others waiting when the action fails -/
def barrierRelease_w2 : O → M U O O := fun self => do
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
    raise exc)
/-- hides the exception -/
def barrierRelease_w3 : O → M U O O := fun self => do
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
    return W.none)
/-- does not tell the others -/
def barrierWaitIn_w1 : O × O → M U O O := fun (self, timeout) => do
  let cond ← W.attr "_cond" self
  let wait_for ← W.call "_.wait_for(_, _)" [cond, (W.clo "lambda" [self]), timeout]
  let b ← W.truth wait_for
  if b = false then do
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
/-- takes a broken barrier for an error of its own -/
def barrierWaitIn_w2 : O × O → M U O O := fun (self, timeout) => do
  let cond ← W.attr "_cond" self
  let wait_for ← W.call "_.wait_for(_, _)" [cond, (W.clo "lambda" [self]), timeout]
  let b ← W.truth wait_for
  if b = false then do
    do_ W "_._break()" [self]
    raise (W.exc "BrokenBarrierError" [])
  else do
    let state ← W.attr "_state" self
    let b2 ← W.test "_ == _" [state, (W.int 1)]
    if b2 = false then do
      raise (W.exc "AssertionError" [])
    else do
      return W.none
/-- does not come back from a broken barrier -/
def barrierWaitInLeft_w1 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  W.call "_ == _" [state, (W.int 1)]
/-- asks the count, which is never 0 here -/
def barrierWaitInLeft_w2 : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  W.call "_ != _" [count, (W.int 0)]
/-- lets new threads in while old ones go out -/
def barrierExit_w1 : O → M U O O := fun self => do
  if true = true then do
    let state ← W.attr "_state" self
    let b ← (do
      let b2 ← W.test "_ == _" [state, (W.int (-1))]
      if b2 = true then do
        return true
      else do
        W.test "_ == _" [state, (W.int 1)])
    if b = true then do
      W.setattr "_state" self (W.int 0)
      let cond ← W.attr "_cond" self
      do_ W "_.notify_all()" [cond]
      return W.none
    else do
      return W.none
  else do
    return W.none
/-- repairs a broken barrier -/
def barrierExit_w2 : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  let b ← W.test "_ == _" [count, (W.int 0)]
  if b = true then do
    let state ← W.attr "_state" self
    let b2 ← (do
      let b3 ← W.test "_ == _" [state, (W.int (-2))]
      if b3 = true then do
        return true
      else do
        let b4 ← W.test "_ == _" [state, (W.int (-1))]
        if b4 = true then do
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
/-- leaves those at the door asleep -/
def barrierExit_w3 : O → M U O O := fun self => do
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
      return W.none
    else do
      return W.none
  else do
    return W.none
/-- leaves a broken barrier broken -/
def barrierReset_w1 : O → M U O O := fun self => do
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
          return ()
      else do
        W.setattr "_state" self (W.int 0)
        return ())
    let cond2 ← W.attr "_cond" self
    do_ W "_.notify_all()" [cond2]
    return W.none
/-- forgets the threads that wait -/
def barrierReset_w2 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let u ← (do
      if false = true then do
        let state ← W.attr "_state" self
        let b ← W.test "_ == _" [state, (W.int 0)]
        if b = true then do
          W.setattr "_state" self (W.int (-1))
          return ()
        else do
          let state2 ← W.attr "_state" self
          let b2 ← W.test "_ == _" [state2, (W.int (-2))]
          if b2 = true then do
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
/-- leaves the threads asleep -/
def barrierReset_w3 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    let count ← W.attr "_count" self
    let b ← W.test "_ > _" [count, (W.int 0)]
    if b = true then do
      let state ← W.attr "_state" self
      let b2 ← W.test "_ == _" [state, (W.int 0)]
      if b2 = true then do
        W.setattr "_state" self (W.int (-1))
        return W.none
      else do
        let state2 ← W.attr "_state" self
        let b3 ← W.test "_ == _" [state2, (W.int (-2))]
        if b3 = true then do
          W.setattr "_state" self (W.int (-1))
          return W.none
        else do
          return W.none
    else do
      W.setattr "_state" self (W.int 0)
      return W.none
/-- does not take the lock -/
def barrierAbort_w1 : O → M U O O := fun self => do
  do_ W "_._break()" [self]
  return W.none
/-- does not wake the threads -/
def barrierAbort_w2 : O → M U O O := fun self => do
  let cond ← W.attr "_cond" self
  withE W cond fun _ => do
    W.setattr "_state" self (W.int (-2))
    return W.none
/-- takes the barrier for one that is being reset -/
def barrierBreak_w1 : O → M U O O := fun self => do
  W.setattr "_state" self (W.int (-1))
  let cond ← W.attr "_cond" self
  do_ W "_.notify_all()" [cond]
  return W.none
/-- wakes one -/
def barrierBreak_w2 : O → M U O O := fun self => do
  W.setattr "_state" self (W.int (-2))
  let cond ← W.attr "_cond" self
  do_ W "_.notify()" [cond]
  return W.none
/-- gives the threads that wait -/
def barrierParties_w1 : O → M U O O := fun self => do
  W.attr "_count" self
/-- gives 1 -/
def barrierParties_w2 : O → M U O O := fun self => do
  return (W.int 1)
/-- counts the threads that go out -/
def barrierNWaiting_w1 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  let b ← W.test "_ == _" [state, (W.int 0)]
  if b = true then do
    W.attr "_count" self
  else do
    W.attr "_count" self
/-- counts only the threads that go out -/
def barrierNWaiting_w2 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  let b ← W.test "_ == _" [state, (W.int 1)]
  if b = true then do
    W.attr "_count" self
  else do
    return (W.int 0)
/-- asks if it is being reset -/
def barrierBroken_w1 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  W.call "_ == _" [state, (W.int (-1))]
/-- takes each state but 0 for broken -/
def barrierBroken_w2 : O → M U O O := fun self => do
  let state ← W.attr "_state" self
  let b ← W.truth state
  return (W.bool b)
end
end PyLean.CoreLibs.ThreadMod
