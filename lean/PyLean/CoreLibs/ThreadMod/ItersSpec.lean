import PyLean.CoreLibs.ThreadMod.Iters

/-! Lib/threading.py: `serialize_iterator`, `synchronized_iterator` and `concurrent_tee`: what each function returns, raises, changes and calls, for every outside -/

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

/-- `serialize_iterator.__init__`: `_iterator` is `iter(iterable)` and `_lock` a new `Lock()`; if `iter` raises, nothing is set. -/
def SerialInitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let iterable := a.2
  after iter := W.call "iter(_)" [iterable];
  put "_iterator" self iter;
  after Lock := W.call "Lock()" [];
  put "_lock" self Lock;
  gives W.none
theorem serialInit_only : Only (fun a s R => SerialInitIs W a s (Ret R) (Err R)) (serialInit W) := by same_p serialInit SerialInitIs []
/-- `serialize_iterator.__iter__`: Gives itself. -/
def SerialIterIs (W : World U O) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives self
theorem serialIter_only : Only (fun a s R => SerialIterIs W a s (Ret R) (Err R)) (serialIter W) := by same_p serialIter SerialIterIs []
/-- `serialize_iterator.__next__`: With `_lock` held, gives `next(self._iterator)`; its exception goes on after the lock is free. -/
def SerialNextIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  WithE W h lock s k fun _ s k h =>
  after iterator := W.attr "_iterator" self;
  after next := W.call "next(_)" [iterator];
  gives next
theorem serialNext_only : Only (fun a s R => SerialNextIs W a s (Ret R) (Err R)) (serialNext W) := by same_p serialNext SerialNextIs []
/-- `serialize_iterator.send`: With `_lock` held, gives `self._iterator.send(value)`. -/
def SerialSendIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let value := a.2
  after lock := W.attr "_lock" self;
  WithE W h lock s k fun _ s k h =>
  after iterator := W.attr "_iterator" self;
  after send := W.call "_.send(_)" [iterator, value];
  gives send
theorem serialSend_only : Only (fun a s R => SerialSendIs W a s (Ret R) (Err R)) (serialSend W) := by same_p serialSend SerialSendIs []
/-- `serialize_iterator.throw`: With `_lock` held, gives `self._iterator.throw(*args)`. -/
def SerialThrowIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let args := a.2
  after lock := W.attr "_lock" self;
  WithE W h lock s k fun _ s k h =>
  after iterator := W.attr "_iterator" self;
  after throw := W.call "_.throw(*_)" [iterator, args];
  gives throw
theorem serialThrow_only : Only (fun a s R => SerialThrowIs W a s (Ret R) (Err R)) (serialThrow W) := by same_p serialThrow SerialThrowIs []
/-- `serialize_iterator.close`: With `_lock` held, gives `self._iterator.close()`. -/
def SerialCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after lock := W.attr "_lock" self;
  WithE W h lock s k fun _ s k h =>
  after iterator := W.attr "_iterator" self;
  after close := W.call "_.close()" [iterator];
  gives close
theorem serialClose_only : Only (fun a s R => SerialCloseIs W a s (Ret R) (Err R)) (serialClose W) := by same_p serialClose SerialCloseIs []
/-- `synchronized_iterator`: `wraps(func)` is called with the function `inner`, which keeps `func`, and what comes back is given. `func` is not called. `inner(*args, **kwargs)` calls `func(*args, **kwargs)` and gives `serialize_iterator` of what it gives. -/
def SynchronizedIteratorIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a
  after wraps := W.call "from functools import wraps" [];
  after val := W.call "_(_)" [wraps, func];
  after inner := W.call "_(_)" [val, (W.clo "inner" [func])];
  gives inner
theorem synchronizedIterator_only : Only (fun a s R => SynchronizedIteratorIs W a s (Ret R) (Err R)) (synchronizedIterator W) := by same_p synchronizedIterator SynchronizedIteratorIs []
/-- `synchronized_iterator.inner`: the function that is given to `wraps(func)`: `func(*args, **kwargs)`, and then gives `serialize_iterator` of what that gave. -/
def SynchronizedIteratorInnerIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a.1
  let args := a.2.1
  let kwargs := a.2.2
  after iterator := W.call "_(*_, **_)" [func, args, kwargs];
  after serialize_iterator := W.call "serialize_iterator(_)" [iterator];
  gives serialize_iterator
theorem synchronizedIteratorInner_only : Only (fun a s R => SynchronizedIteratorInnerIs W a s (Ret R) (Err R)) (synchronizedIteratorInner W) := by same_p synchronizedIteratorInner SynchronizedIteratorInnerIs []
/-- `concurrent_tee`: `n < 0`: ValueError(`n must be a non-negative integer`). `n == 0`: the empty tuple, and the iterable is not touched. Else a tuple of `_concurrent_tee(iterable)` and one `_concurrent_tee` of that first one for each item of `range(n - 1)`; n is 2 if it is left out. -/
def ConcurrentTeeIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let iterable := a.1
  let num := a.2.getD (W.int 2)
  after b := W.test "_ < _" [num, (W.int 0)];
  if b = true then
    h (W.exc "ValueError" [(W.s "n must be a non-negative integer")]) s
  else
    after b2 := W.test "_ == _" [num, (W.int 0)];
    if b2 = true then
      gives (W.tup [])
    else
      after iterator := W.call "_concurrent_tee(_)" [iterable];
      after val := W.call "_ - _" [num, (W.int 1)];
      after range := W.call "range(_)" [val];
      Over W h n range [iterator] (fun (result : List O) x' s k =>
        after concurrent_tee := W.call "_concurrent_tee(_)" [iterator];
        gives (result ++ [concurrent_tee])) s fun result2 s =>
      gives (W.tup result2)
theorem concurrentTee_only (n : Nat) : Only (fun a s R => ConcurrentTeeIs W n a s (Ret R) (Err R)) (concurrentTee W n) := by same_p concurrentTee ConcurrentTeeIs []
/-- `_concurrent_tee.__init__`: From another `_concurrent_tee`, its `iterator`, `link` and `lock` are taken as they are. From another object, `iterator` is `iter(iterable)`, `link` a new list of two None and `lock` a new `Lock()`. -/
def TeeInitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let iterable := a.2
  after b := W.test "isinstance(_, _concurrent_tee)" [iterable];
  if b = true then
    after iterator := W.attr "iterator" iterable;
    put "iterator" self iterator;
    after link := W.attr "link" iterable;
    put "link" self link;
    after lock := W.attr "lock" iterable;
    put "lock" self lock;
    gives W.none
  else
    after iter := W.call "iter(_)" [iterable];
    put "iterator" self iter;
    put "link" self (W.lst [W.none, W.none]);
    after Lock := W.call "Lock()" [];
    put "lock" self Lock;
    gives W.none
theorem teeInit_only : Only (fun a s R => TeeInitIs W a s (Ret R) (Err R)) (teeInit W) := by same_p teeInit TeeInitIs []
/-- `_concurrent_tee.__iter__`: Gives itself. -/
def TeeIterIs (W : World U O) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives self
theorem teeIter_only : Only (fun a s R => TeeIterIs W a s (Ret R) (Err R)) (teeIter W) := by same_p teeIter TeeIterIs []
/-- `_concurrent_tee.__next__`: `link` is read once. If `link[1]` is None then, with `lock` held, it is asked again, and if it is still None, `link[0]` is `next(iterator)` and after that `link[1]` a new list of two None; an exception of `next` goes out, with the link as it was. Then the link is taken apart into the value, which is given, and the next link, which is `self.link`. -/
def TeeNextIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after link2 := W.attr "link" self;
  after item := W.call "_[_]" [link2, (W.int 1)];
  let k := fun (u : Unit) (s : U) => (
    after pr := W.pair link2;
    put "link" self pr.2;
    gives pr.1 : Prop)
  if W.isNone item = true then
    after lock := W.attr "lock" self;
    WithE W h lock s k fun _ s k h =>
    after item2 := W.call "_[_]" [link2, (W.int 1)];
    if W.isNone item2 = true then
      after iterator := W.attr "iterator" self;
      after next := W.call "next(_)" [iterator];
      then! W.call "_[_] = _" [link2, (W.int 0), next];
      then! W.call "_[_] = _" [link2, (W.int 1), (W.lst [W.none, W.none])];
      gives ()
    else
      gives ()
  else
    gives ()
theorem teeNext_only : Only (fun a s R => TeeNextIs W a s (Ret R) (Err R)) (teeNext W) := by same_p teeNext TeeNextIs []
end
end PyLean.CoreLibs.ThreadMod
