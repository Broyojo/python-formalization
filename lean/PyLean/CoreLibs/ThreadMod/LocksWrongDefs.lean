import PyLean.CoreLibs.ThreadMod.Locks

/-! Functions that one could write in place of those of Locks.lean, each with one mistake of meaning. They are refuted in LocksWrong.lean. -/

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

/-- forgets the function -/
def setprofile_w1 : O → M U O O := fun func => do
  do_ W "_profile_hook = _" [W.none]
  return W.none
/-- sets the hook of the running thread too -/
def setprofile_w2 : O → M U O O := fun func => do
  do_ W "_profile_hook = _" [func]
  do_ W "_sys.setprofile(_)" [func]
  return W.none
/-- sets only the hook of the running thread -/
def setprofileAllThreads_w1 : O → M U O O := fun func => do
  do_ W "setprofile(_)" [func]
  do_ W "_sys.setprofile(_)" [func]
  return W.none
/-- stores the function as the trace hook -/
def setprofileAllThreads_w2 : O → M U O O := fun func => do
  do_ W "settrace(_)" [func]
  do_ W "_sys._setprofileallthreads(_)" [func]
  return W.none
/-- gives the trace hook -/
def getprofile_w1 : Unit → M U O O := fun _ => do
  W.call "_trace_hook" []
/-- always gives None -/
def getprofile_w2 : Unit → M U O O := fun _ => do
  return W.none
/-- forgets the function -/
def settrace_w1 : O → M U O O := fun func => do
  do_ W "_trace_hook = _" [W.none]
  return W.none
/-- sets the hook of the running thread too -/
def settrace_w2 : O → M U O O := fun func => do
  do_ W "_trace_hook = _" [func]
  do_ W "_sys.settrace(_)" [func]
  return W.none
/-- sets only the hook of the running thread -/
def settraceAllThreads_w1 : O → M U O O := fun func => do
  do_ W "settrace(_)" [func]
  do_ W "_sys.settrace(_)" [func]
  return W.none
/-- stores the function as the profile hook -/
def settraceAllThreads_w2 : O → M U O O := fun func => do
  do_ W "setprofile(_)" [func]
  do_ W "_sys._settraceallthreads(_)" [func]
  return W.none
/-- gives the profile hook -/
def gettrace_w1 : Unit → M U O O := fun _ => do
  W.call "_profile_hook" []
/-- always gives None -/
def gettrace_w2 : Unit → M U O O := fun _ => do
  return W.none
/-- takes the lock of Python where there is one of C -/
def rlockNew_w1 : Unit → M U O O := fun _ => do
  let CRLock ← W.call "_CRLock" []
  if W.isNone CRLock = false then do
    W.call "_PyRLock()" []
  else do
    W.call "_CRLock()" []
/-- always gives the lock of Python -/
def rlockNew_w2 : Unit → M U O O := fun _ => do
  let CRLock ← W.call "_CRLock" []
  if W.isNone CRLock = true then do
    W.call "_PyRLock()" []
  else do
    W.call "_PyRLock()" []
/-- starts with a count of 1 -/
def rlockInit_w1 : O → M U O O := fun self => do
  let allocate_lock ← W.call "_allocate_lock()" []
  W.setattr "_block" self allocate_lock
  W.setattr "_owner" self W.none
  W.setattr "_count" self (W.int 1)
  return W.none
/-- belongs to the thread that made it -/
def rlockInit_w2 : O → M U O O := fun self => do
  let allocate_lock ← W.call "_allocate_lock()" []
  W.setattr "_block" self allocate_lock
  let get_ident ← W.call "get_ident()" []
  W.setattr "_owner" self get_ident
  W.setattr "_count" self (W.int 0)
  return W.none
/-- shows the thread, not its name -/
def rlockRepr_w1 : O → M U O O := fun self => do
  let owner2 ← W.attr "_owner" self
  let owner ← (do
    tryX (do
      W.call "_[_]" [(W.glob "_active"), owner2]) (on W "KeyError" fun exc => do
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
/-- takes the count for the state of the lock -/
def rlockRepr_w2 : O → M U O O := fun self => do
  let owner2 ← W.attr "_owner" self
  let owner ← (do
    tryX (do
      let item ← W.call "_[_]" [(W.glob "_active"), owner2]
      W.attr "name" item) (on W "KeyError" fun exc => do
      return owner2))
  let count ← W.attr "_count" self
  let b ← W.truth count
  let val ← (do
    if b = true then do
      return (W.s "locked")
    else do
      return (W.s "unlocked"))
  let class' ← W.attr "__class__" self
  let module ← W.attr "__module__" class'
  let class'2 ← W.attr "__class__" self
  let qualname ← W.attr "__qualname__" class'2
  let count2 ← W.attr "_count" self
  let id ← W.call "id(_)" [self]
  let hex ← W.call "hex(_)" [id]
  let txt ← W.text val
  let txt2 ← W.text module
  let txt3 ← W.text qualname
  let txt4 ← W.repr owner
  let txt5 ← W.text count2
  let txt6 ← W.text hex
  return (W.str (cs "<" ++ txt ++ cs " " ++ txt2 ++ cs "." ++ txt3 ++ cs " object owner=" ++ txt4 ++ cs " count=" ++ txt5 ++ cs " at " ++ txt6 ++ cs ">"))
/-- keeps the count -/
def rlockAtForkReinit_w1 : O → M U O O := fun self => do
  let block ← W.attr "_block" self
  do_ W "_._at_fork_reinit()" [block]
  W.setattr "_owner" self W.none
  return W.none
/-- releases the lock in place of making it new -/
def rlockAtForkReinit_w2 : O → M U O O := fun self => do
  let block ← W.attr "_block" self
  do_ W "_.release()" [block]
  W.setattr "_owner" self W.none
  W.setattr "_count" self (W.int 0)
  return W.none
/-- does not count the second time -/
def rlockAcquire_w1 : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
  let blocking := blocking'.getD (W.bool true)
  let timeout := timeout'.getD (W.int (-1))
  let me ← W.call "get_ident()" []
  let owner ← W.attr "_owner" self
  let b ← W.test "_ == _" [owner, me]
  if b = true then do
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
/-- does not pass the timeout on -/
def rlockAcquire_w2 : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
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
    let rc ← W.call "_.acquire(_)" [block, blocking]
    let b2 ← W.truth rc
    let u ← (do
      if b2 = true then do
        W.setattr "_owner" self me
        W.setattr "_count" self (W.int 1)
        return ()
      else do
        return ())
    return rc
/-- takes itself for the owner when the lock was not free -/
def rlockAcquire_w3 : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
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
    let u ← (do
      if true = true then do
        W.setattr "_owner" self me
        W.setattr "_count" self (W.int 1)
        return ()
      else do
        return ())
    return rc
/-- lets every thread in while the lock is held -/
def rlockAcquire_w4 : O × Option O × Option O → M U O O := fun (self, blocking', timeout') => do
  let blocking := blocking'.getD (W.bool true)
  let timeout := timeout'.getD (W.int (-1))
  let me ← W.call "get_ident()" []
  let count ← W.attr "_count" self
  let b ← W.truth count
  if b = true then do
    let count2 ← W.attr "_count" self
    let val ← W.call "_ += _" [count2, (W.int 1)]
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
/-- frees the lock with the first release -/
def rlockRelease_w1 : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  let get_ident ← W.call "get_ident()" []
  let b ← W.test "_ != _" [owner, get_ident]
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")])
  else do
    let count ← W.attr "_count" self
    let many ← W.call "_ - _" [count, (W.int 1)]
    W.setattr "_count" self many
    if true = true then do
      W.setattr "_owner" self W.none
      let block ← W.attr "_block" self
      do_ W "_.release()" [block]
      return W.none
    else do
      return W.none
/-- frees the lock before it forgets the owner, which can be the next one by then -/
def rlockRelease_w2 : O → M U O O := fun self => do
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
      let block ← W.attr "_block" self
      do_ W "_.release()" [block]
      W.setattr "_owner" self W.none
      return W.none
    else do
      return W.none
/-- lets another thread release the lock -/
def rlockRelease_w3 : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  let b ← W.truth count
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")])
  else do
    let count2 ← W.attr "_count" self
    let many ← W.call "_ - _" [count2, (W.int 1)]
    W.setattr "_count" self many
    let b2 ← W.truth many
    if b2 = false then do
      W.setattr "_owner" self W.none
      let block ← W.attr "_block" self
      do_ W "_.release()" [block]
      return W.none
    else do
      return W.none
/-- keeps the lock after an exception -/
def rlockExit_w1 : O × O × O × O → M U O O := fun (self, typ, v, tb) => do
  if W.isNone typ = true then do
    do_ W "_.release()" [self]
    return W.none
  else do
    return W.none
/-- frees the lock at the inner of two blocks -/
def rlockExit_w2 : O × O × O × O → M U O O := fun (self, typ, v, tb) => do
  let block ← W.attr "_block" self
  do_ W "_.release()" [block]
  return W.none
/-- asks if this thread has the lock -/
def rlockLocked_w1 : O → M U O O := fun self => do
  W.call "_._is_owned()" [self]
/-- asks the count -/
def rlockLocked_w2 : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  let b ← W.truth count
  return (W.bool b)
/-- does not wait for the lock -/
def rlockAcquireRestore_w1 : O × O → M U O O := fun (self, state) => do
  let block ← W.attr "_block" self
  do_ W "_.acquire(_)" [block, (W.bool false)]
  let pr ← W.pair state
  W.setattr "_count" self pr.1
  W.setattr "_owner" self pr.2
  return W.none
/-- takes the count for the owner -/
def rlockAcquireRestore_w2 : O × O → M U O O := fun (self, state) => do
  let block ← W.attr "_block" self
  do_ W "_.acquire()" [block]
  let pr ← W.pair state
  W.setattr "_owner" self pr.1
  W.setattr "_count" self pr.2
  return W.none
/-- asks the owner and not the count -/
def rlockReleaseSave_w1 : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  if W.isNone owner = true then do
    raise (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")])
  else do
    let count2 ← W.attr "_count" self
    W.setattr "_count" self (W.int 0)
    let owner3 ← W.attr "_owner" self
    W.setattr "_owner" self W.none
    let block ← W.attr "_block" self
    do_ W "_.release()" [block]
    return (W.tup [count2, owner3])
/-- forgets how often the lock was taken -/
def rlockReleaseSave_w2 : O → M U O O := fun self => do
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
    return (W.tup [(W.int 1), owner2])
/-- keeps the lock -/
def rlockReleaseSave_w3 : O → M U O O := fun self => do
  let count ← W.attr "_count" self
  let b ← W.test "_ == _" [count, (W.int 0)]
  if b = true then do
    raise (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")])
  else do
    let count3 ← W.attr "_count" self
    W.setattr "_count" self (W.int 0)
    let owner2 ← W.attr "_owner" self
    W.setattr "_owner" self W.none
    return (W.tup [count3, owner2])
/-- asks if any thread has the lock -/
def rlockIsOwned_w1 : O → M U O O := fun self => do
  let block ← W.attr "_block" self
  W.call "_.locked()" [block]
/-- asks if there is an owner -/
def rlockIsOwned_w2 : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  return (W.bool !(W.isNone owner))
/-- gives the count of another thread -/
def rlockRecursionCount_w1 : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  let get_ident ← W.call "get_ident()" []
  let b ← W.test "_ != _" [owner, get_ident]
  if b = true then do
    W.attr "_count" self
  else do
    W.attr "_count" self
/-- gives 1 for each lock that is held -/
def rlockRecursionCount_w2 : O → M U O O := fun self => do
  let owner ← W.attr "_owner" self
  let get_ident ← W.call "get_ident()" []
  let b ← W.test "_ != _" [owner, get_ident]
  if b = true then do
    return (W.int 0)
  else do
    return (W.int 1)
/-- replaces a lock that is false -/
def conditionInit_w1 : O × Option O → M U O O := fun (self, lock') => do
  let lock := lock'.getD W.none
  let b ← W.truth lock
  let lock2 ← (do
    if b = false then do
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
  let b2 ← W.test "hasattr(_, '_release_save')" [lock2]
  let u ← (do
    if b2 = true then do
      let release_save ← W.attr "_release_save" lock2
      W.setattr "_release_save" self release_save
      return ()
    else do
      return ())
  let b3 ← W.test "hasattr(_, '_acquire_restore')" [lock2]
  let u2 ← (do
    if b3 = true then do
      let acquire_restore ← W.attr "_acquire_restore" lock2
      W.setattr "_acquire_restore" self acquire_restore
      return ()
    else do
      return ())
  let b4 ← W.test "hasattr(_, '_is_owned')" [lock2]
  let u3 ← (do
    if b4 = true then do
      let is_owned ← W.attr "_is_owned" lock2
      W.setattr "_is_owned" self is_owned
      return ()
    else do
      return ())
  let deque ← W.call "_deque()" []
  W.setattr "_waiters" self deque
  return W.none
/-- makes a lock that one cannot take twice -/
def conditionInit_w2 : O × Option O → M U O O := fun (self, lock') => do
  let lock := lock'.getD W.none
  let lock2 ← (do
    if W.isNone lock = true then do
      W.call "Lock()" []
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
/-- frees an RLock only once -/
def conditionInit_w3 : O × Option O → M U O O := fun (self, lock') => do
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
      let release2 ← W.attr "release" lock2
      W.setattr "_release_save" self release2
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
/-- asks for another method than the one that it takes -/
def conditionInit_w4 : O × Option O → M U O O := fun (self, lock') => do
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
  let b3 ← W.test "hasattr(_, '_release_save')" [lock2]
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
/-- keeps the waiters, whose threads are gone -/
def conditionAtForkReinit_w1 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  do_ W "_._at_fork_reinit()" [lock]
  return W.none
/-- keeps the state of the lock -/
def conditionAtForkReinit_w2 : O → M U O O := fun self => do
  let waiters ← W.attr "_waiters" self
  do_ W "_.clear()" [waiters]
  return W.none
/-- gives the condition -/
def conditionEnter_w1 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  do_ W "_.__enter__()" [lock]
  return self
/-- does not wait for the lock -/
def conditionEnter_w2 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  W.call "_.acquire(_)" [lock, (W.bool false)]
/-- drops the answer of the lock -/
def conditionExit_w1 : O × O → M U O O := fun (self, args) => do
  let lock ← W.attr "_lock" self
  do_ W "_.__exit__(*_)" [lock, args]
  return W.none
/-- releases the lock by another way and does not pass the exception -/
def conditionExit_w2 : O × O → M U O O := fun (self, args) => do
  let lock ← W.attr "_lock" self
  W.call "_.release()" [lock]
/-- shows the waiters -/
def conditionRepr_w1 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  let waiters ← W.attr "_waiters" self
  let txt ← W.text lock
  let txt2 ← W.text waiters
  return (W.str (cs "<Condition(" ++ txt ++ cs ", " ++ txt2 ++ cs ")>"))
/-- shows itself again -/
def conditionRepr_w2 : O → M U O O := fun self => do
  let waiters ← W.attr "_waiters" self
  let len ← W.num "len(_)" [waiters]
  let txt ← W.text self
  let txt2 ← W.text (W.int len)
  return (W.str (cs "<Condition(" ++ txt ++ cs ", " ++ txt2 ++ cs ")>"))
/-- gives what the lock gives -/
def conditionReleaseSave_w1 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  W.call "_.release()" [lock]
/-- keeps the lock -/
def conditionReleaseSave_w2 : O → M U O O := fun self => do
  return W.none
/-- does not wait for the lock -/
def conditionAcquireRestore_w1 : O × O → M U O O := fun (self, x') => do
  let lock ← W.attr "_lock" self
  do_ W "_.acquire(_)" [lock, (W.bool false)]
  return W.none
/-- gives what the lock gives -/
def conditionAcquireRestore_w2 : O × O → M U O O := fun (self, x') => do
  let lock ← W.attr "_lock" self
  W.call "_.acquire()" [lock]
/-- keeps the lock that it has only tried -/
def conditionIsOwned_w1 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  let acquire ← W.call "_.acquire(_)" [lock, (W.bool false)]
  let b ← W.truth acquire
  if b = true then do
    return (W.bool false)
  else do
    return (W.bool true)
/-- waits for the lock -/
def conditionIsOwned_w2 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  let acquire ← W.call "_.acquire()" [lock]
  let b ← W.truth acquire
  if b = true then do
    let lock2 ← W.attr "_lock" self
    do_ W "_.release()" [lock2]
    return (W.bool false)
  else do
    return (W.bool true)
/-- always gives True -/
def conditionIsOwned_w3 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  let acquire ← W.call "_.acquire(_)" [lock, (W.bool false)]
  let b ← W.truth acquire
  if b = true then do
    let lock2 ← W.attr "_lock" self
    do_ W "_.release()" [lock2]
    return (W.bool true)
  else do
    return (W.bool true)
/-- frees the lock before it is among the waiters, so that a notify in between is lost -/
def conditionWait_w1 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let is_owned ← W.call "_._is_owned()" [self]
  let b ← W.truth is_owned
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot wait on un-acquired lock")])
  else do
    let waiter ← W.call "_allocate_lock()" []
    do_ W "_.acquire()" [waiter]
    let saved_state ← W.call "_._release_save()" [self]
    let waiters ← W.attr "_waiters" self
    do_ W "_.append(_)" [waiters, waiter]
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
/-- comes back without the lock -/
def conditionWait_w2 : O × Option O → M U O O := fun (self, timeout') => do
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
    let b4 ← W.truth gotit4
    if b4 = false then do
      tryX (do
        let waiters3 ← W.attr "_waiters" self
        do_ W "_.remove(_)" [waiters3, waiter]
        return gotit4) (on W "ValueError" fun exc3 => do
        return gotit4)
    else do
      return gotit4
/-- leaves its waiter behind after a timeout -/
def conditionWait_w3 : O × Option O → M U O O := fun (self, timeout') => do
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
    finallyX (do
      if W.isNone timeout = true then do
        do_ W "_.acquire()" [waiter]
        return (W.bool true)
      else do
        let b2 ← W.test "_ <= _" [timeout, (W.int 0)]
        if b2 = true then do
          W.call "_.acquire(_)" [waiter, (W.bool false)]
        else do
          W.call "_.acquire(_, _)" [waiter, (W.bool true), timeout]) (do
      do_ W "_._acquire_restore(_)" [self, saved_state]
      if false = true then do
        tryX (do
          let waiters2 ← W.attr "_waiters" self
          do_ W "_.remove(_)" [waiters2, waiter]
          return ()) (on W "ValueError" fun exc => do
          return ())
      else do
        return ())
/-- says True after a timeout -/
def conditionWait_w4 : O × Option O → M U O O := fun (self, timeout') => do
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
    let gotit3 ← (do
      tryX (do
        if W.isNone timeout = true then do
          do_ W "_.acquire()" [waiter]
          return (W.bool true)
        else do
          let b2 ← W.test "_ <= _" [timeout, (W.int 0)]
          if b2 = true then do
            W.call "_.acquire(_)" [waiter, (W.bool false)]
          else do
            do_ W "_.acquire(_, _)" [waiter, (W.bool true), timeout]
            return (W.bool true)) (onAll fun exc => do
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
    let b4 ← W.truth gotit3
    if b4 = false then do
      tryX (do
        let waiters3 ← W.attr "_waiters" self
        do_ W "_.remove(_)" [waiters3, waiter]
        return gotit3) (on W "ValueError" fun exc3 => do
        return gotit3)
    else do
      return gotit3
/-- waits for the whole timeout each time -/
def conditionWaitFor_w1 (n : Nat) : O × O × Option O → M U O O := fun (self, predicate, timeout') => do
  let timeout := timeout'.getD W.none
  let result ← W.call "_()" [predicate]
  let r2 ← (do
    whileX W (fun (st : O × O) => do
      let b ← W.truth st.2
      if b = false then do
        if W.isNone timeout = false then do
          if W.isNone st.1 = true then do
            let time ← W.call "_time()" []
            let endtime ← W.call "_ + _" [time, timeout]
            do_ W "_.wait(_)" [self, timeout]
            let result2 ← W.call "_()" [predicate]
            return (.inl (endtime, result2))
          else do
            let b2 ← W.test "_ <= _" [timeout, (W.int 0)]
            if b2 = true then do
              return (.inr (st.1, st.2))
            else do
              do_ W "_.wait(_)" [self, timeout]
              let result3 ← W.call "_()" [predicate]
              return (.inl (st.1, result3))
        else do
          do_ W "_.wait(_)" [self, timeout]
          let result4 ← W.call "_()" [predicate]
          return (.inl (st.1, result4))
      else do
        return (.inr (st.1, st.2))) n (W.none, result))
  return r2.2
/-- always says True -/
def conditionWaitFor_w2 (n : Nat) : O × O × Option O → M U O O := fun (self, predicate, timeout') => do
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
  return (W.bool true)
/-- waits once more with a timeout of 0 -/
def conditionWaitFor_w3 (n : Nat) : O × O × Option O → M U O O := fun (self, predicate, timeout') => do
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
            let b2 ← W.test "_ < _" [waittime, (W.int 0)]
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
/-- waits before it asks for the first time -/
def conditionWaitFor_w4 (n : Nat) : O × O × Option O → M U O O := fun (self, predicate, timeout') => do
  let timeout := timeout'.getD W.none
  let r2 ← (do
    whileX W (fun (st : O × O × O) => do
      let b ← W.truth st.2.2
      if b = false then do
        if W.isNone st.2.1 = false then do
          if W.isNone st.1 = true then do
            let time ← W.call "_time()" []
            let endtime ← W.call "_ + _" [time, st.2.1]
            do_ W "_.wait(_)" [self, st.2.1]
            let result ← W.call "_()" [predicate]
            return (.inl (endtime, st.2.1, result))
          else do
            let time2 ← W.call "_time()" []
            let waittime ← W.call "_ - _" [st.1, time2]
            let b2 ← W.test "_ <= _" [waittime, (W.int 0)]
            if b2 = true then do
              return (.inr (st.1, waittime, st.2.2))
            else do
              do_ W "_.wait(_)" [self, waittime]
              let result2 ← W.call "_()" [predicate]
              return (.inl (st.1, waittime, result2))
        else do
          do_ W "_.wait(_)" [self, st.2.1]
          let result3 ← W.call "_()" [predicate]
          return (.inl (st.1, st.2.1, result3))
      else do
        return (.inr (st.1, st.2.1, st.2.2))) n (W.none, timeout, (W.bool false)))
  return r2.2.2
/-- wakes all -/
def conditionNotify_w1 (n : Nat) : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let is_owned ← W.call "_._is_owned()" [self]
  let b ← W.truth is_owned
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot notify on un-acquired lock")])
  else do
    let waiters2 ← W.attr "_waiters" self
    let num5 ← (do
      whileX W (fun (num2 : O) => do
        let b2 ← W.truth waiters2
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
/-- wakes the last one -/
def conditionNotify_w2 (n : Nat) : O × Option O → M U O O := fun (self, num') => do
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
          let waiter ← W.call "_[_]" [waiters2, (W.int (-1))]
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
/-- does not count -/
def conditionNotify_w3 (n : Nat) : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let is_owned ← W.call "_._is_owned()" [self]
  let b ← W.truth is_owned
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot notify on un-acquired lock")])
  else do
    let waiters2 ← W.attr "_waiters" self
    let u3 ← (do
      whileX W (fun (u : Unit) => do
        let b2 ← (do
          let b3 ← W.truth waiters2
          if b3 = true then do
            W.test "_ > _" [num, (W.int 0)]
          else do
            return false)
        if b2 = true then do
          let waiter ← W.call "_[_]" [waiters2, (W.int 0)]
          let fine ← (do
            tryX (do
              do_ W "_.release()" [waiter]
              return true) (on W "RuntimeError" fun exc => do
              return false))
          let u2 ← (do
            if fine = true then do
              return ()
            else do
              return ())
          tryX (do
            do_ W "_.remove(_)" [waiters2, waiter]
            return (.inl ())) (on W "ValueError" fun exc2 => do
            return (.inl ()))
        else do
          return (.inr ())) n ())
    return W.none
/-- counts a waiter that is awake already -/
def conditionNotify_w4 (n : Nat) : O × Option O → M U O O := fun (self, num') => do
  let num := num'.getD (W.int 1)
  let is_owned ← W.call "_._is_owned()" [self]
  let b ← W.truth is_owned
  if b = false then do
    raise (W.exc "RuntimeError" [(W.s "cannot notify on un-acquired lock")])
  else do
    let waiters2 ← W.attr "_waiters" self
    let num6 ← (do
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
              return (true, num2)) (on W "RuntimeError" fun exc => do
              let num3 ← W.call "_ -= _" [num2, (W.int 1)]
              return (false, num3)))
          let num4 ← (do
            if fine.1 = true then do
              W.call "_ -= _" [fine.2, (W.int 1)]
            else do
              return fine.2)
          tryX (do
            do_ W "_.remove(_)" [waiters2, waiter]
            return (.inl num4)) (on W "ValueError" fun exc2 => do
            return (.inl num4))
        else do
          return (.inr num2)) n num)
    return W.none
/-- wakes one -/
def conditionNotifyAll_w1 : O → M U O O := fun self => do
  do_ W "_.notify(_)" [self, (W.int 1)]
  return W.none
/-- leaves one asleep -/
def conditionNotifyAll_w2 : O → M U O O := fun self => do
  let waiters ← W.attr "_waiters" self
  let len ← W.num "len(_)" [waiters]
  let val ← W.call "_ - _" [(W.int len), (W.int 1)]
  do_ W "_.notify(_)" [self, val]
  return W.none
/-- wakes one -/
def conditionNotifyAllOld_w1 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "notifyAll() is deprecated, use notify_all() instead"), (W.glob "DeprecationWarning"), (W.int 2)]
  do_ W "_.notify()" [self]
  return W.none
/-- warns of its own line -/
def conditionNotifyAllOld_w2 : O → M U O O := fun self => do
  let warnings ← W.call "import warnings" []
  do_ W "_.warn(_, _, stacklevel=_)" [warnings, (W.s "notifyAll() is deprecated, use notify_all() instead"), (W.glob "DeprecationWarning"), (W.int 1)]
  do_ W "_.notify_all()" [self]
  return W.none
end
end PyLean.CoreLibs.ThreadMod
