import PyLean.CoreLibs.ThreadMod.Base

/-! Lib/threading.py: the hooks, `_RLock` and `Condition`, CPython 3.15.2, over the world of steps -/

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

/-- Lib/threading.py:77-84 -/
def setprofile : O → M U O O := fun func => do
  do_ W "_profile_hook = _" [func]
  return W.none
/-- Lib/threading.py:86-94 -/
def setprofileAllThreads : O → M U O O := fun func => do
  do_ W "setprofile(_)" [func]
  do_ W "_sys._setprofileallthreads(_)" [func]
  return W.none
/-- Lib/threading.py:96-98 -/
def getprofile : Unit → M U O O := fun _ => do
  W.call "_profile_hook" []
/-- Lib/threading.py:100-107 -/
def settrace : O → M U O O := fun func => do
  do_ W "_trace_hook = _" [func]
  return W.none
/-- Lib/threading.py:109-117 -/
def settraceAllThreads : O → M U O O := fun func => do
  do_ W "settrace(_)" [func]
  do_ W "_sys._settraceallthreads(_)" [func]
  return W.none
/-- Lib/threading.py:119-121 -/
def gettrace : Unit → M U O O := fun _ => do
  W.call "_trace_hook" []
/-- Lib/threading.py:127-138 -/
def rlockNew : Unit → M U O O := fun _ => do
  let CRLock ← W.call "_CRLock" []
  if W.isNone CRLock = true then do
    W.call "_PyRLock()" []
  else do
    W.call "_CRLock()" []
/-- Lib/threading.py:150-153 -/
def rlockInit : O → M U O O := fun self => do
  let allocate_lock ← W.call "_allocate_lock()" []
  W.setattr "_block" self allocate_lock
  W.setattr "_owner" self W.none
  W.setattr "_count" self (W.int 0)
  return W.none
/-- Lib/threading.py:155-168 -/
def rlockRepr : O → M U O O := fun self => do
  let owner2 ← W.attr "_owner" self
  let owner ← (do
    tryX (do
      let item ← W.call "_[_]" [(W.glob "_active"), owner2]
      W.attr "name" item) (on W "KeyError" fun exc => do
      return owner2))
  let locked ← W.call "_.locked()" [self]
  let b ← W.truth locked
  let val ← (do
    if b = true then do
      return (W.s "locked")
    else do
      return (W.s "unlocked"))
  let class' ← W.attr "__class__" self
  let module ← W.attr "__module__" class'
  let class'2 ← W.attr "__class__" self
  let qualname ← W.attr "__qualname__" class'2
  let count ← W.attr "_count" self
  let id ← W.call "id(_)" [self]
  let hex ← W.call "hex(_)" [id]
  let txt ← W.text val
  let txt2 ← W.text module
  let txt3 ← W.text qualname
  let txt4 ← W.repr owner
  let txt5 ← W.text count
  let txt6 ← W.text hex
  return (W.str (cs "<" ++ txt ++ cs " " ++ txt2 ++ cs "." ++ txt3 ++ cs " object owner=" ++ txt4 ++ cs " count=" ++ txt5 ++ cs " at " ++ txt6 ++ cs ">"))
/-- Lib/threading.py:170-173 -/
def rlockAtForkReinit : O → M U O O := fun self => do
  let block ← W.attr "_block" self
  do_ W "_._at_fork_reinit()" [block]
  W.setattr "_owner" self W.none
  W.setattr "_count" self (W.int 0)
  return W.none
/-- Lib/threading.py:175-209 -/
def rlockAcquire : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
  let blocking := blocking'.getD (W.bool true)
  let timeout := timeout'.getD (W.int (-1))
  let me ← W.call "get_ident()" []
  let owner ← W.attr "_owner" self
  let b ← W.test "_ == _" [owner, me]
  if b = true then do
    let count ← W.attr "_count" self
    let val ← W.call "_ += _" [count, (W.int 1)]
    W.setattr "_count" self val
    return (W.int 1)
  else do
    let block ← W.attr "_block" self
    let rc ← W.call "_.acquire(_, _)" [block, blocking, timeout]
    let b2 ← W.truth rc
    let u ← (do
      if b2 = true then do
        W.setattr "_owner" self me
        W.setattr "_count" self (W.int 1)
        return ()
      else do
        return ())
    return rc
/-- Lib/threading.py:213-234 -/
def rlockRelease : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  let get_ident ← W.call "get_ident()" []
  let b ← W.test "_ != _" [owner, get_ident]
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")])
  else do
    let count ← W.attr "_count" self
    let many ← W.call "_ - _" [count, (W.int 1)]
    W.setattr "_count" self many
    let b2 ← W.truth many
    if b2 = false then do
      W.setattr "_owner" self W.none
      let block ← W.attr "_block" self
      do_ W "_.release()" [block]
      return W.none
    else do
      return W.none
/-- Lib/threading.py:236-237 -/
def rlockExit : O × O × O × O → M U O O := fun (self, typ, v, tb) => do
  do_ W "_.release()" [self]
  return W.none
/-- Lib/threading.py:239-241 -/
def rlockLocked : O → M U O O := fun self => do
  let block ← W.attr "_block" self
  W.call "_.locked()" [block]
/-- Lib/threading.py:245-247 -/
def rlockAcquireRestore : O × O → M U O O := fun (self, state) => do
  let block ← W.attr "_block" self
  do_ W "_.acquire()" [block]
  let pr ← W.pair state
  W.setattr "_count" self pr.1
  W.setattr "_owner" self pr.2
  return W.none
/-- Lib/threading.py:249-257 -/
def rlockReleaseSave : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  let b ← W.test "_ == _" [count, (W.int 0)]
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")])
  else do
    let count3 ← W.attr "_count" self
    W.setattr "_count" self (W.int 0)
    let owner2 ← W.attr "_owner" self
    W.setattr "_owner" self W.none
    let block ← W.attr "_block" self
    do_ W "_.release()" [block]
    return (W.tup [count3, owner2])
/-- Lib/threading.py:259-260 -/
def rlockIsOwned : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  let get_ident ← W.call "get_ident()" []
  W.call "_ == _" [owner, get_ident]
/-- Lib/threading.py:264-267 -/
def rlockRecursionCount : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  let get_ident ← W.call "get_ident()" []
  let b ← W.test "_ != _" [owner, get_ident]
  if b = true then do
    return (W.int 0)
  else do
    W.attr "_count" self
/-- Lib/threading.py:284-301 -/
def conditionInit : O × Option O → M U O O := fun (self, lock') => do
  let lock := lock'.getD W.none
  let lock2 ← (do
    if W.isNone lock = true then do
      W.call "RLock()" []
    else do
      return lock)
  W.setattr "_lock" self lock2
  let acquire ← W.attr "acquire" lock2
  W.setattr "acquire" self acquire
  let release ← W.attr "release" lock2
  W.setattr "release" self release
  let locked ← W.attr "locked" lock2
  W.setattr "locked" self locked
  let b ← W.test "hasattr(_, '_release_save')" [lock2]
  let u ← (do
    if b = true then do
      let release_save ← W.attr "_release_save" lock2
      W.setattr "_release_save" self release_save
      return ()
    else do
      return ())
  let b2 ← W.test "hasattr(_, '_acquire_restore')" [lock2]
  let u2 ← (do
    if b2 = true then do
      let acquire_restore ← W.attr "_acquire_restore" lock2
      W.setattr "_acquire_restore" self acquire_restore
      return ()
    else do
      return ())
  let b3 ← W.test "hasattr(_, '_is_owned')" [lock2]
  let u3 ← (do
    if b3 = true then do
      let is_owned ← W.attr "_is_owned" lock2
      W.setattr "_is_owned" self is_owned
      return ()
    else do
      return ())
  let deque ← W.call "_deque()" []
  W.setattr "_waiters" self deque
  return W.none
/-- Lib/threading.py:303-305 -/
def conditionAtForkReinit : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  do_ W "_._at_fork_reinit()" [lock]
  let waiters ← W.attr "_waiters" self
  do_ W "_.clear()" [waiters]
  return W.none
/-- Lib/threading.py:307-308 -/
def conditionEnter : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  W.call "_.__enter__()" [lock]
/-- Lib/threading.py:310-311 -/
def conditionExit : O × O → M U O O := fun (self, args) => do
  let lock ← W.attr "_lock" self
  W.call "_.__exit__(*_)" [lock, args]
/-- Lib/threading.py:313-314 -/
def conditionRepr : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  let waiters ← W.attr "_waiters" self
  let len ← W.num "len(_)" [waiters]
  let txt ← W.text lock
  let txt2 ← W.text (W.int len)
  return (W.str (cs "<Condition(" ++ txt ++ cs ", " ++ txt2 ++ cs ")>"))
/-- Lib/threading.py:316-317 -/
def conditionReleaseSave : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  do_ W "_.release()" [lock]
  return W.none
/-- Lib/threading.py:319-320 -/
def conditionAcquireRestore : O × O → M U O O := fun (self, x') => do
  let lock ← W.attr "_lock" self
  do_ W "_.acquire()" [lock]
  return W.none
/-- Lib/threading.py:322-329 -/
def conditionIsOwned : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  let acquire ← W.call "_.acquire(_)" [lock, (W.bool false)]
  let b ← W.truth acquire
  if b = true then do
    let lock2 ← W.attr "_lock" self
    do_ W "_.release()" [lock2]
    return (W.bool false)
  else do
    return (W.bool true)
/-- Lib/threading.py:331-378 -/
def conditionWait : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let is_owned ← W.call "_._is_owned()" [self]
  let b ← W.truth is_owned
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot wait on un-acquired lock")])
  else do
    let waiter ← W.call "_allocate_lock()" []
    do_ W "_.acquire()" [waiter]
    let waiters ← W.attr "_waiters" self
    do_ W "_.append(_)" [waiters, waiter]
    let saved_state ← W.call "_._release_save()" [self]
    let gotit4 ← (do
      tryX (do
        if W.isNone timeout = true then do
          do_ W "_.acquire()" [waiter]
          return (W.bool true)
        else do
          let b2 ← W.test "_ <= _" [timeout, (W.int 0)]
          if b2 = true then do
            W.call "_.acquire(_)" [waiter, (W.bool false)]
          else do
            W.call "_.acquire(_, _)" [waiter, (W.bool true), timeout]) (onAll fun exc => do
        do_ W "_._acquire_restore(_)" [self, saved_state]
        let b3 ← W.truth (W.bool false)
        if b3 = false then do
          let u ← (do
            tryX (do
              let waiters2 ← W.attr "_waiters" self
              do_ W "_.remove(_)" [waiters2, waiter]
              return ()) (on W "ValueError" fun exc2 => do
              return ()))
          raise exc
        else do
          raise exc))
    do_ W "_._acquire_restore(_)" [self, saved_state]
    let b4 ← W.truth gotit4
    if b4 = false then do
      tryX (do
        let waiters3 ← W.attr "_waiters" self
        do_ W "_.remove(_)" [waiters3, waiter]
        return gotit4) (on W "ValueError" fun exc3 => do
        return gotit4)
    else do
      return gotit4
/-- Lib/threading.py:380-401 -/
def conditionWaitFor (n : Nat) : O × O × Option O → M U O O := fun (self, predicate, timeout') => do
  let timeout := timeout'.getD W.none
  let result ← W.call "_()" [predicate]
  let r2 ← (do
    whileX W (fun (st : O × O × O) => do
      let b ← W.truth st.2.2
      if b = false then do
        if W.isNone st.2.1 = false then do
          if W.isNone st.1 = true then do
            let time ← W.call "_time()" []
            let endtime ← W.call "_ + _" [time, st.2.1]
            do_ W "_.wait(_)" [self, st.2.1]
            let result2 ← W.call "_()" [predicate]
            return (.inl (endtime, st.2.1, result2))
          else do
            let time2 ← W.call "_time()" []
            let waittime ← W.call "_ - _" [st.1, time2]
            let b2 ← W.test "_ <= _" [waittime, (W.int 0)]
            if b2 = true then do
              return (.inr (st.1, waittime, st.2.2))
            else do
              do_ W "_.wait(_)" [self, waittime]
              let result3 ← W.call "_()" [predicate]
              return (.inl (st.1, waittime, result3))
        else do
          do_ W "_.wait(_)" [self, st.2.1]
          let result4 ← W.call "_()" [predicate]
          return (.inl (st.1, st.2.1, result4))
      else do
        return (.inr (st.1, st.2.1, st.2.2))) n (W.none, timeout, result))
  return r2.2.2
/-- Lib/threading.py:403-431 -/
def conditionNotify (n : Nat) : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let is_owned ← W.call "_._is_owned()" [self]
  let b ← W.truth is_owned
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot notify on un-acquired lock")])
  else do
    let waiters2 ← W.attr "_waiters" self
    let num5 ← (do
      whileX W (fun (num2 : O) => do
        let b2 ← (do
          let b3 ← W.truth waiters2
          if b3 = true then do
            W.test "_ > _" [num2, (W.int 0)]
          else do
            return false)
        if b2 = true then do
          let waiter ← W.call "_[_]" [waiters2, (W.int 0)]
          let fine ← (do
            tryX (do
              do_ W "_.release()" [waiter]
              return true) (on W "RuntimeError" fun exc => do
              return false))
          let num3 ← (do
            if fine = true then do
              W.call "_ -= _" [num2, (W.int 1)]
            else do
              return num2)
          tryX (do
            do_ W "_.remove(_)" [waiters2, waiter]
            return (.inl num3)) (on W "ValueError" fun exc2 => do
            return (.inl num3))
        else do
          return (.inr num2)) n num)
    return W.none
/-- Lib/threading.py:433-440 -/
def conditionNotifyAll : O → M U O O := fun self => do
  let waiters ← W.attr "_waiters" self
  let len ← W.num "len(_)" [waiters]
  do_ W "_.notify(_)" [self, (W.int len)]
  return W.none
/-- Lib/threading.py:442-451 -/
def conditionNotifyAllOld : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "notifyAll() is deprecated, use notify_all() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  do_ W "_.notify_all()" [self]
  return W.none
end
end PyLean.CoreLibs.ThreadMod
