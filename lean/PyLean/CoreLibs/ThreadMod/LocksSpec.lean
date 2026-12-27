import PyLean.CoreLibs.ThreadMod.Locks

/-! Lib/threading.py: the hooks, `_RLock` and `Condition`: what each function returns, raises, changes and calls, for every outside -/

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

/-- `setprofile`: `_profile_hook` becomes `func`; None is given. The running thread's own hook is not set. -/
def SetprofileIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a
  then! W.call "_profile_hook = _" [func];
  gives W.none
theorem setprofile_only : Only (fun a s R => SetprofileIs W a s (Ret R) (Err R)) (setprofile W) := by same_p setprofile SetprofileIs []
/-- `setprofile_all_threads`: `setprofile(func)`, then `_sys._setprofileallthreads(func)`, in this order; None is given. -/
def SetprofileAllThreadsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a
  then! W.call "setprofile(_)" [func];
  then! W.call "_sys._setprofileallthreads(_)" [func];
  gives W.none
theorem setprofileAllThreads_only : Only (fun a s R => SetprofileAllThreadsIs W a s (Ret R) (Err R)) (setprofileAllThreads W) := by same_p setprofileAllThreads SetprofileAllThreadsIs []
/-- `getprofile`: Gives `_profile_hook` as it is. -/
def GetprofileIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after profile_hook := W.call "_profile_hook" [];
  gives profile_hook
theorem getprofile_only : Only (fun a s R => GetprofileIs W a s (Ret R) (Err R)) (getprofile W) := by same_p getprofile GetprofileIs []
/-- `settrace`: `_trace_hook` becomes `func`; None is given. The running thread's own hook is not set. -/
def SettraceIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a
  then! W.call "_trace_hook = _" [func];
  gives W.none
theorem settrace_only : Only (fun a s R => SettraceIs W a s (Ret R) (Err R)) (settrace W) := by same_p settrace SettraceIs []
/-- `settrace_all_threads`: `settrace(func)`, then `_sys._settraceallthreads(func)`, in this order; None is given. -/
def SettraceAllThreadsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a
  then! W.call "settrace(_)" [func];
  then! W.call "_sys._settraceallthreads(_)" [func];
  gives W.none
theorem settraceAllThreads_only : Only (fun a s R => SettraceAllThreadsIs W a s (Ret R) (Err R)) (settraceAllThreads W) := by same_p settraceAllThreads SettraceAllThreadsIs []
/-- `gettrace`: Gives `_trace_hook` as it is. -/
def GettraceIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after trace_hook := W.call "_trace_hook" [];
  gives trace_hook
theorem gettrace_only : Only (fun a s R => GettraceIs W a s (Ret R) (Err R)) (gettrace W) := by same_p gettrace GettraceIs []
/-- `RLock`: Gives a new `_PyRLock()` if `_CRLock` is None, else a new `_CRLock()`. -/
def RlockNewIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after CRLock := W.call "_CRLock" [];
  if W.isNone CRLock = true then
    after PyRLock := W.call "_PyRLock()" [];
    gives PyRLock
  else
    after CRLock2 := W.call "_CRLock()" [];
    gives CRLock2
theorem rlockNew_only : Only (fun a s R => RlockNewIs W a s (Ret R) (Err R)) (rlockNew W) := by same_p rlockNew RlockNewIs []
/-- `_RLock.__init__`: `_block` is a new lock, `_owner` None and `_count` 0, set in this order. -/
def RlockInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after allocate_lock := W.call "_allocate_lock()" [];
  put "_block" self allocate_lock;
  put "_owner" self W.none;
  put "_count" self (W.int 0);
  gives W.none
theorem rlockInit_only : Only (fun a s R => RlockInitIs W a s (Ret R) (Err R)) (rlockInit W) := by same_p rlockInit RlockInitIs []
/-- `_RLock.__repr__`: The text `<locked M.Q object owner=O count=N at H>` or `<unlocked ...`: which one says the truth of `self.locked()`, M and Q are `__module__` and `__qualname__` of the class, N the count, H `hex(id(self))`; O is the repr of the name of the thread that `_active` has for the owner, or of the owner itself if one of the two look-ups raises a KeyError. -/
def RlockReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after owner2 := W.attr "_owner" self;
  let k := fun (owner : O) (s : U) => (
    after locked := W.call "_.locked()" [self];
    after b := W.truth locked;
    let k := fun (val : O) (s : U) => (
      after class' := W.attr "__class__" self;
      after module := W.attr "__module__" class';
      after class'2 := W.attr "__class__" self;
      after qualname := W.attr "__qualname__" class'2;
      after count := W.attr "_count" self;
      after id := W.call "id(_)" [self];
      after hex := W.call "hex(_)" [id];
      after txt := W.text val;
      after txt2 := W.text module;
      after txt3 := W.text qualname;
      after txt4 := W.repr owner;
      after txt5 := W.text count;
      after txt6 := W.text hex;
      gives (W.str (cs "<" ++ txt ++ cs " " ++ txt2 ++ cs "." ++ txt3 ++ cs " object owner=" ++ txt4 ++ cs " count=" ++ txt5 ++ cs " at " ++ txt6 ++ cs ">")) : Prop)
    if b = true then
      gives (W.s "locked")
    else
      gives (W.s "unlocked") : Prop)
  let h := fun (exc : O) (s : U) => (
    if W.isExc "KeyError" exc = true then
      gives owner2
    else
      h exc s : Prop)
  after item := W.call "_[_]" [(W.glob "_active"), owner2];
  after owner3 := W.attr "name" item;
  gives owner3
theorem rlockRepr_only : Only (fun a s R => RlockReprIs W a s (Ret R) (Err R)) (rlockRepr W) := by same_p rlockRepr RlockReprIs []
/-- `_RLock._at_fork_reinit`: `_block._at_fork_reinit()`, then `_owner` is None and `_count` 0. -/
def RlockAtForkReinitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after block := W.attr "_block" self;
  then! W.call "_._at_fork_reinit()" [block];
  put "_owner" self W.none;
  put "_count" self (W.int 0);
  gives W.none
theorem rlockAtForkReinit_only : Only (fun a s R => RlockAtForkReinitIs W a s (Ret R) (Err R)) (rlockAtForkReinit W) := by same_p rlockAtForkReinit RlockAtForkReinitIs []
/-- `_RLock.acquire`: If `_owner == get_ident()`, `_count` grows by one and 1 is given; `_block` is not touched. Else `_block.acquire(blocking, timeout)` with both arguments passed on, True and -1 if they are left out; if what it gives is true, `_owner` is this thread and `_count` 1; it is given in each case. -/
def RlockAcquireIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let blocking := a.2.1.getD (W.bool true)
  let timeout := a.2.2.getD (W.int (-1))
  after me := W.call "get_ident()" [];
  after owner := W.attr "_owner" self;
  after b := W.test "_ == _" [owner, me];
  if b = true then
    after count := W.attr "_count" self;
    after val := W.call "_ += _" [count, (W.int 1)];
    put "_count" self val;
    gives (W.int 1)
  else
    after block := W.attr "_block" self;
    after rc := W.call "_.acquire(_, _)" [block, blocking, timeout];
    after b2 := W.truth rc;
    let k := fun (u : Unit) (s : U) => (
      gives rc : Prop)
    if b2 = true then
      put "_owner" self me;
      put "_count" self (W.int 1);
      gives ()
    else
      gives ()
theorem rlockAcquire_only : Only (fun a s R => RlockAcquireIs W a s (Ret R) (Err R)) (rlockAcquire W) := by same_p rlockAcquire RlockAcquireIs []
/-- `_RLock.release`: If `_owner != get_ident()`: RuntimeError(`cannot release un-acquired lock`), and nothing changes. Else `_count` is one less, and if it is 0 (false) then `_owner` is None and after that `_block.release()` is called. -/
def RlockReleaseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after owner := W.attr "_owner" self;
  after get_ident := W.call "get_ident()" [];
  after b := W.test "_ != _" [owner, get_ident];
  if b = true then
    h (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")]) s
  else
    after count := W.attr "_count" self;
    after many := W.call "_ - _" [count, (W.int 1)];
    put "_count" self many;
    after b2 := W.truth many;
    if b2 = false then
      put "_owner" self W.none;
      after block := W.attr "_block" self;
      then! W.call "_.release()" [block];
      gives W.none
    else
      gives W.none
theorem rlockRelease_only : Only (fun a s R => RlockReleaseIs W a s (Ret R) (Err R)) (rlockRelease W) := by same_p rlockRelease RlockReleaseIs []
/-- `_RLock.__exit__`: `self.release()`, whatever the arguments are; None is given, so an exception goes on. -/
def RlockExitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let typ := a.2.1
  let v := a.2.2.1
  let tb := a.2.2.2
  then! W.call "_.release()" [self];
  gives W.none
theorem rlockExit_only : Only (fun a s R => RlockExitIs W a s (Ret R) (Err R)) (rlockExit W) := by same_p rlockExit RlockExitIs []
/-- `_RLock.locked`: Gives `_block.locked()` as it is. -/
def RlockLockedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after block := W.attr "_block" self;
  after locked := W.call "_.locked()" [block];
  gives locked
theorem rlockLocked_only : Only (fun a s R => RlockLockedIs W a s (Ret R) (Err R)) (rlockLocked W) := by same_p rlockLocked RlockLockedIs []
/-- `_RLock._acquire_restore`: `_block.acquire()`; then `state` is taken apart into two, `_count` and `_owner`, set in this order. A state of another length raises after the lock was taken. -/
def RlockAcquireRestoreIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let state := a.2
  after block := W.attr "_block" self;
  then! W.call "_.acquire()" [block];
  after pr := W.pair state;
  put "_count" self pr.1;
  put "_owner" self pr.2;
  gives W.none
theorem rlockAcquireRestore_only : Only (fun a s R => RlockAcquireRestoreIs W a s (Ret R) (Err R)) (rlockAcquireRestore W) := by same_p rlockAcquireRestore RlockAcquireRestoreIs []
/-- `_RLock._release_save`: If `_count == 0`: RuntimeError(`cannot release un-acquired lock`). Else `_count` is 0, `_owner` None, then `_block.release()`, and the old count and the old owner are given as a pair. -/
def RlockReleaseSaveIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after count := W.attr "_count" self;
  after b := W.test "_ == _" [count, (W.int 0)];
  if b = true then
    h (W.exc "RuntimeError" [(W.s "cannot release un-acquired lock")]) s
  else
    after count3 := W.attr "_count" self;
    put "_count" self (W.int 0);
    after owner2 := W.attr "_owner" self;
    put "_owner" self W.none;
    after block := W.attr "_block" self;
    then! W.call "_.release()" [block];
    gives (W.tup [count3, owner2])
theorem rlockReleaseSave_only : Only (fun a s R => RlockReleaseSaveIs W a s (Ret R) (Err R)) (rlockReleaseSave W) := by same_p rlockReleaseSave RlockReleaseSaveIs []
/-- `_RLock._is_owned`: Gives `_owner == get_ident()`, whatever object that is. -/
def RlockIsOwnedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after owner := W.attr "_owner" self;
  after get_ident := W.call "get_ident()" [];
  after val := W.call "_ == _" [owner, get_ident];
  gives val
theorem rlockIsOwned_only : Only (fun a s R => RlockIsOwnedIs W a s (Ret R) (Err R)) (rlockIsOwned W) := by same_p rlockIsOwned RlockIsOwnedIs []
/-- `_RLock._recursion_count`: 0 if `_owner != get_ident()`, else `_count`. -/
def RlockRecursionCountIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after owner := W.attr "_owner" self;
  after get_ident := W.call "get_ident()" [];
  after b := W.test "_ != _" [owner, get_ident];
  if b = true then
    gives (W.int 0)
  else
    after count := W.attr "_count" self;
    gives count
theorem rlockRecursionCount_only : Only (fun a s R => RlockRecursionCountIs W a s (Ret R) (Err R)) (rlockRecursionCount W) := by same_p rlockRecursionCount RlockRecursionCountIs []
/-- `Condition.__init__`: `lock` is a new `RLock()` if it is None or left out, and any other object is taken as it is, also a false one. `_lock`, and its `acquire`, `release` and `locked` are kept; `_release_save`, `_acquire_restore` and `_is_owned` are each kept if the lock has them; `_waiters` is a new deque. -/
def ConditionInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let lock := a.2.getD W.none
  let k := fun (lock2 : O) (s : U) => (
    put "_lock" self lock2;
    after acquire := W.attr "acquire" lock2;
    put "acquire" self acquire;
    after release := W.attr "release" lock2;
    put "release" self release;
    after locked := W.attr "locked" lock2;
    put "locked" self locked;
    after b := W.test "hasattr(_, '_release_save')" [lock2];
    let k := fun (u : Unit) (s : U) => (
      after b2 := W.test "hasattr(_, '_acquire_restore')" [lock2];
      let k := fun (u2 : Unit) (s : U) => (
        after b3 := W.test "hasattr(_, '_is_owned')" [lock2];
        let k := fun (u3 : Unit) (s : U) => (
          after deque := W.call "_deque()" [];
          put "_waiters" self deque;
          gives W.none : Prop)
        if b3 = true then
          after is_owned := W.attr "_is_owned" lock2;
          put "_is_owned" self is_owned;
          gives ()
        else
          gives () : Prop)
      if b2 = true then
        after acquire_restore := W.attr "_acquire_restore" lock2;
        put "_acquire_restore" self acquire_restore;
        gives ()
      else
        gives () : Prop)
    if b = true then
      after release_save := W.attr "_release_save" lock2;
      put "_release_save" self release_save;
      gives ()
    else
      gives () : Prop)
  if W.isNone lock = true then
    after lock3 := W.call "RLock()" [];
    gives lock3
  else
    gives lock
theorem conditionInit_only : Only (fun a s R => ConditionInitIs W a s (Ret R) (Err R)) (conditionInit W) := by same_p conditionInit ConditionInitIs []
/-- `Condition._at_fork_reinit`: `_lock._at_fork_reinit()`, then `_waiters.clear()`. -/
def ConditionAtForkReinitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  then! W.call "_._at_fork_reinit()" [lock];
  after waiters := W.attr "_waiters" self;
  then! W.call "_.clear()" [waiters];
  gives W.none
theorem conditionAtForkReinit_only : Only (fun a s R => ConditionAtForkReinitIs W a s (Ret R) (Err R)) (conditionAtForkReinit W) := by same_p conditionAtForkReinit ConditionAtForkReinitIs []
/-- `Condition.__enter__`: Gives what `_lock.__enter__()` gives. -/
def ConditionEnterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  after enter := W.call "_.__enter__()" [lock];
  gives enter
theorem conditionEnter_only : Only (fun a s R => ConditionEnterIs W a s (Ret R) (Err R)) (conditionEnter W) := by same_p conditionEnter ConditionEnterIs []
/-- `Condition.__exit__`: Gives what `_lock.__exit__(*args)` gives, with all arguments passed on. -/
def ConditionExitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let args := a.2
  after lock := W.attr "_lock" self;
  after exit := W.call "_.__exit__(*_)" [lock, args];
  gives exit
theorem conditionExit_only : Only (fun a s R => ConditionExitIs W a s (Ret R) (Err R)) (conditionExit W) := by same_p conditionExit ConditionExitIs []
/-- `Condition.__repr__`: The text `<Condition(L, N)>` with the text of `_lock` and the number of waiters. -/
def ConditionReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  after waiters := W.attr "_waiters" self;
  after len := W.num "len(_)" [waiters];
  after txt := W.text lock;
  after txt2 := W.text (W.int len);
  gives (W.str (cs "<Condition(" ++ txt ++ cs ", " ++ txt2 ++ cs ")>"))
theorem conditionRepr_only : Only (fun a s R => ConditionReprIs W a s (Ret R) (Err R)) (conditionRepr W) := by same_p conditionRepr ConditionReprIs []
/-- `Condition._release_save`: `_lock.release()`; None is given. -/
def ConditionReleaseSaveIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  then! W.call "_.release()" [lock];
  gives W.none
theorem conditionReleaseSave_only : Only (fun a s R => ConditionReleaseSaveIs W a s (Ret R) (Err R)) (conditionReleaseSave W) := by same_p conditionReleaseSave ConditionReleaseSaveIs []
/-- `Condition._acquire_restore`: `_lock.acquire()` without a timeout; the argument is not looked at, and None is given, also if the lock says that it was not taken. -/
def ConditionAcquireRestoreIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let x' := a.2
  after lock := W.attr "_lock" self;
  then! W.call "_.acquire()" [lock];
  gives W.none
theorem conditionAcquireRestore_only : Only (fun a s R => ConditionAcquireRestoreIs W a s (Ret R) (Err R)) (conditionAcquireRestore W) := by same_p conditionAcquireRestore ConditionAcquireRestoreIs []
/-- `Condition._is_owned`: `_lock.acquire(False)`: if that is true the lock was free, so it is released again and False is given, else True. -/
def ConditionIsOwnedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  after acquire := W.call "_.acquire(_)" [lock, (W.bool false)];
  after b := W.truth acquire;
  if b = true then
    after lock2 := W.attr "_lock" self;
    then! W.call "_.release()" [lock2];
    gives (W.bool false)
  else
    gives (W.bool true)
theorem conditionIsOwned_only : Only (fun a s R => ConditionIsOwnedIs W a s (Ret R) (Err R)) (conditionIsOwned W) := by same_p conditionIsOwned ConditionIsOwnedIs []
/-- `Condition.wait`: If `self._is_owned()` is false: RuntimeError(`cannot wait on un-acquired lock`). Else a new lock is made, taken and put at the end of `_waiters`, and `self._release_save()` is called; an exception up to here goes out, and the waiter stays in `_waiters` if it is there. Then the waiter is taken again: `acquire()` and True without a timeout, what `acquire(False)` gives with a timeout `<= 0`, else what `acquire(True, timeout)` gives. After each outcome of this, `self._acquire_restore` gets what `_release_save` gave, and if the waiter was not taken it is removed from `_waiters`, where a ValueError is ignored. An exception of the wait goes on after that. -/
def ConditionWaitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  after is_owned := W.call "_._is_owned()" [self];
  after b := W.truth is_owned;
  if b = false then
    h (W.exc "RuntimeError" [(W.s "cannot wait on un-acquired lock")]) s
  else
    after waiter := W.call "_allocate_lock()" [];
    then! W.call "_.acquire()" [waiter];
    after waiters := W.attr "_waiters" self;
    then! W.call "_.append(_)" [waiters, waiter];
    after saved_state := W.call "_._release_save()" [self];
    let k := fun (gotit4 : O) (s : U) => (
      then! W.call "_._acquire_restore(_)" [self, saved_state];
      after b4 := W.truth gotit4;
      if b4 = false then
        let h := fun (exc3 : O) (s : U) => (
          if W.isExc "ValueError" exc3 = true then
            gives gotit4
          else
            h exc3 s : Prop)
        after waiters3 := W.attr "_waiters" self;
        then! W.call "_.remove(_)" [waiters3, waiter];
        gives gotit4
      else
        gives gotit4 : Prop)
    let h := fun (exc : O) (s : U) => (
      then! W.call "_._acquire_restore(_)" [self, saved_state];
      after b3 := W.truth (W.bool false);
      if b3 = false then
        let k := fun (u : Unit) (s : U) => (
          h exc s : Prop)
        let h := fun (exc2 : O) (s : U) => (
          if W.isExc "ValueError" exc2 = true then
            gives ()
          else
            h exc2 s : Prop)
        after waiters2 := W.attr "_waiters" self;
        then! W.call "_.remove(_)" [waiters2, waiter];
        gives ()
      else
        h exc s : Prop)
    let k := fun (gotit : O) (s : U) => (
      gives gotit : Prop)
    if W.isNone timeout = true then
      then! W.call "_.acquire()" [waiter];
      gives (W.bool true)
    else
      after b2 := W.test "_ <= _" [timeout, (W.int 0)];
      if b2 = true then
        after gotit2 := W.call "_.acquire(_)" [waiter, (W.bool false)];
        gives gotit2
      else
        after gotit3 := W.call "_.acquire(_, _)" [waiter, (W.bool true), timeout];
        gives gotit3
theorem conditionWait_only : Only (fun a s R => ConditionWaitIs W a s (Ret R) (Err R)) (conditionWait W) := by same_p conditionWait ConditionWaitIs []
/-- `Condition.wait_for`: `predicate()` until it is true, with a `self.wait` before each new call. With a timeout None, or none, `wait(None)` each time. Else the end is `_time()` plus the timeout, computed before the first `wait(timeout)`; later the rest of the time is computed anew, and if it is `<= 0` the last answer of the predicate is given without a wait. In each case the last answer is given as it is. -/
def ConditionWaitForIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let predicate := a.2.1
  let timeout := a.2.2.getD W.none
  after result := W.call "_()" [predicate];
  While W h (fun (st : O × O × O) s k =>
    after b := W.truth st.2.2;
    if b = false then
      if W.isNone st.2.1 = false then
        if W.isNone st.1 = true then
          after time := W.call "_time()" [];
          after endtime := W.call "_ + _" [time, st.2.1];
          then! W.call "_.wait(_)" [self, st.2.1];
          after result2 := W.call "_()" [predicate];
          gives (.inl (endtime, st.2.1, result2))
        else
          after time2 := W.call "_time()" [];
          after waittime := W.call "_ - _" [st.1, time2];
          after b2 := W.test "_ <= _" [waittime, (W.int 0)];
          if b2 = true then
            gives (.inr (st.1, waittime, st.2.2))
          else
            then! W.call "_.wait(_)" [self, waittime];
            after result3 := W.call "_()" [predicate];
            gives (.inl (st.1, waittime, result3))
      else
        then! W.call "_.wait(_)" [self, st.2.1];
        after result4 := W.call "_()" [predicate];
        gives (.inl (st.1, st.2.1, result4))
    else
      gives (.inr (st.1, st.2.1, st.2.2))) n (W.none, timeout, result) s fun r2 s =>
  gives r2.2.2
theorem conditionWaitFor_only (n : Nat) : Only (fun a s R => ConditionWaitForIs W n a s (Ret R) (Err R)) (conditionWaitFor W n) := by same_p conditionWaitFor ConditionWaitForIs []
/-- `Condition.notify`: If `self._is_owned()` is false: RuntimeError(`cannot notify on un-acquired lock`). Else, as long as `_waiters` is true and `n > 0`, with n 1 if it is left out: the first waiter is released, which makes n one less, unless it raises a RuntimeError; then it is removed from `_waiters`, where a ValueError is ignored. None is given. -/
def ConditionNotifyIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let num := a.2.getD (W.int 1)
  after is_owned := W.call "_._is_owned()" [self];
  after b := W.truth is_owned;
  if b = false then
    h (W.exc "RuntimeError" [(W.s "cannot notify on un-acquired lock")]) s
  else
    after waiters2 := W.attr "_waiters" self;
    While W h (fun (num2 : O) s k =>
      let k := fun (b2 : Bool) (s : U) => (
        if b2 = true then
          after waiter := W.call "_[_]" [waiters2, (W.int 0)];
          let k := fun (fine : Bool) (s : U) => (
            let k := fun (num3 : O) (s : U) => (
              let h := fun (exc2 : O) (s : U) => (
                if W.isExc "ValueError" exc2 = true then
                  gives (.inl num3)
                else
                  h exc2 s : Prop)
              then! W.call "_.remove(_)" [waiters2, waiter];
              gives (.inl num3) : Prop)
            if fine = true then
              after num4 := W.call "_ -= _" [num2, (W.int 1)];
              gives num4
            else
              gives num2 : Prop)
          let h := fun (exc : O) (s : U) => (
            if W.isExc "RuntimeError" exc = true then
              gives false
            else
              h exc s : Prop)
          then! W.call "_.release()" [waiter];
          gives true
        else
          gives (.inr num2) : Prop)
      after b3 := W.truth waiters2;
      if b3 = true then
        after b4 := W.test "_ > _" [num2, (W.int 0)];
        gives b4
      else
        gives false) n num s fun num5 s =>
    gives W.none
theorem conditionNotify_only (n : Nat) : Only (fun a s R => ConditionNotifyIs W n a s (Ret R) (Err R)) (conditionNotify W n) := by same_p conditionNotify ConditionNotifyIs []
/-- `Condition.notify_all`: `self.notify` with the number of `_waiters` at this time. -/
def ConditionNotifyAllIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after waiters := W.attr "_waiters" self;
  after len := W.num "len(_)" [waiters];
  then! W.call "_.notify(_)" [self, (W.int len)];
  gives W.none
theorem conditionNotifyAll_only : Only (fun a s R => ConditionNotifyAllIs W a s (Ret R) (Err R)) (conditionNotifyAll W) := by same_p conditionNotifyAll ConditionNotifyAllIs []
/-- `Condition.notifyAll`: Warns with DeprecationWarning, `notifyAll() is deprecated, use notify_all() instead` and stacklevel 2, and then `self.notify_all()` is called and None given; if the warning is raised, nothing more is done. -/
def ConditionNotifyAllOldIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "notifyAll() is deprecated, use notify_all() instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  then! W.call "_.notify_all()" [self];
  gives W.none
theorem conditionNotifyAllOld_only : Only (fun a s R => ConditionNotifyAllOldIs W a s (Ret R) (Err R)) (conditionNotifyAllOld W) := by same_p conditionNotifyAllOld ConditionNotifyAllOldIs []
end
end PyLean.CoreLibs.ThreadMod
