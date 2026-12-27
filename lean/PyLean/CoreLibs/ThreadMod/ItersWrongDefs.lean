import PyLean.CoreLibs.ThreadMod.Iters

/-! Functions that one could write in place of those of Iters.lean, each with one mistake of meaning. They are refuted in ItersWrong.lean. -/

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

/-- does not ask for the iterator -/
def serialInit_w1 : O × O → M U O O := fun (self, iterable) => do
  W.setattr "_iterator" self iterable
  let Lock ← W.call "Lock()" []
  W.setattr "_lock" self Lock
  return W.none
/-- has a lock that one thread can take twice -/
def serialInit_w2 : O × O → M U O O := fun (self, iterable) => do
  let iter ← W.call "iter(_)" [iterable]
  W.setattr "_iterator" self iter
  let RLock ← W.call "RLock()" []
  W.setattr "_lock" self RLock
  return W.none
/-- gives the iterator without the lock -/
def serialIter_w1 : O → M U O O := fun self => do
  W.attr "_iterator" self
/-- gives a new one -/
def serialIter_w2 : O → M U O O := fun self => do
  W.call "serialize_iterator(_)" [self]
/-- does not take the lock -/
def serialNext_w1 : O → M U O O := fun self => do
  let iterator ← W.attr "_iterator" self
  W.call "next(_)" [iterator]
/-- loses the item -/
def serialNext_w2 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    do_ W "next(_)" [iterator]
    return W.none
/-- does not take the lock -/
def serialSend_w1 : O × O → M U O O := fun (self, value) => do
  let iterator ← W.attr "_iterator" self
  W.call "_.send(_)" [iterator, value]
/-- loses the value -/
def serialSend_w2 : O × O → M U O O := fun (self, value) => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    W.call "_.send(_)" [iterator, W.none]
/-- does not take the lock -/
def serialThrow_w1 : O × O → M U O O := fun (self, args) => do
  let iterator ← W.attr "_iterator" self
  W.call "_.throw(*_)" [iterator, args]
/-- gives the arguments as one -/
def serialThrow_w2 : O × O → M U O O := fun (self, args) => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    W.call "_.throw(_)" [iterator, args]
/-- does not take the lock -/
def serialClose_w1 : O → M U O O := fun self => do
  let iterator ← W.attr "_iterator" self
  W.call "_.close()" [iterator]
/-- loses the answer -/
def serialClose_w2 : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    do_ W "_.close()" [iterator]
    return W.none
/-- gives the function without the name of the first -/
def synchronizedIterator_w1 : O → M U O O := fun func => do
  let wraps ← W.call "from functools import wraps" []
  return (W.clo "inner" [func])
/-- gives the function itself -/
def synchronizedIterator_w2 : O → M U O O := fun func => do
  let wraps ← W.call "from functools import wraps" []
  let val ← W.call "_(_)" [wraps, func]
  let inner ← W.call "_(_)" [val, (W.clo "inner" [func])]
  return func
/-- gives the iterator without a lock -/
def synchronizedIteratorInner_w1 : O × O × O → M U O O := fun (func, args, kwargs) => do
  W.call "_(*_, **_)" [func, args, kwargs]
/-- loses the keywords -/
def synchronizedIteratorInner_w2 : O × O × O → M U O O := fun (func, args, kwargs) => do
  let iterator ← W.call "_(*_)" [func, args]
  W.call "serialize_iterator(_)" [iterator]
/-- gives the same object several times -/
def concurrentTee_w1 (n : Nat) : O × Option O → M U O O := fun (iterable, num') => do
  let num := num'.getD (W.int 2)
  let b ← W.test "_ < _" [num, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be a non-negative integer")])
  else do
    let b2 ← W.test "_ == _" [num, (W.int 0)]
    if b2 = true then do
      return (W.tup [])
    else do
      let iterator ← W.call "_concurrent_tee(_)" [iterable]
      let val ← W.call "_ - _" [num, (W.int 1)]
      let range ← W.call "range(_)" [val]
      let result2 ← (do
        over W n range [iterator] fun (result : List O) x' => do
          return (result ++ [iterator]))
      return (W.tup result2)
/-- asks the iterable for several iterators -/
def concurrentTee_w2 (n : Nat) : O × Option O → M U O O := fun (iterable, num') => do
  let num := num'.getD (W.int 2)
  let b ← W.test "_ < _" [num, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be a non-negative integer")])
  else do
    let b2 ← W.test "_ == _" [num, (W.int 0)]
    if b2 = true then do
      return (W.tup [])
    else do
      let iterator ← W.call "_concurrent_tee(_)" [iterable]
      let val ← W.call "_ - _" [num, (W.int 1)]
      let range ← W.call "range(_)" [val]
      let result2 ← (do
        over W n range [iterator] fun (result : List O) x' => do
          let concurrent_tee ← W.call "_concurrent_tee(_)" [iterable]
          return (result ++ [concurrent_tee]))
      return (W.tup result2)
/-- gives one too many -/
def concurrentTee_w3 (n : Nat) : O × Option O → M U O O := fun (iterable, num') => do
  let num := num'.getD (W.int 2)
  let b ← W.test "_ < _" [num, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be a non-negative integer")])
  else do
    let b2 ← W.test "_ == _" [num, (W.int 0)]
    if b2 = true then do
      return (W.tup [])
    else do
      let iterator ← W.call "_concurrent_tee(_)" [iterable]
      let range ← W.call "range(_)" [num]
      let result2 ← (do
        over W n range [iterator] fun (result : List O) x' => do
          let concurrent_tee ← W.call "_concurrent_tee(_)" [iterator]
          return (result ++ [concurrent_tee]))
      return (W.tup result2)
/-- refuses 0 -/
def concurrentTee_w4 (n : Nat) : O × Option O → M U O O := fun (iterable, num') => do
  let num := num'.getD (W.int 2)
  let b ← W.test "_ <= _" [num, (W.int 0)]
  if b = true then do
    raise (W.exc "ValueError" [(W.s "n must be a non-negative integer")])
  else do
    let b2 ← W.test "_ == _" [num, (W.int 0)]
    if b2 = true then do
      return (W.tup [])
    else do
      let iterator ← W.call "_concurrent_tee(_)" [iterable]
      let val ← W.call "_ - _" [num, (W.int 1)]
      let range ← W.call "range(_)" [val]
      let result2 ← (do
        over W n range [iterator] fun (result : List O) x' => do
          let concurrent_tee ← W.call "_concurrent_tee(_)" [iterator]
          return (result ++ [concurrent_tee]))
      return (W.tup result2)
/-- has a lock of its own for the shared iterator -/
def teeInit_w1 : O × O → M U O O := fun (self, iterable) => do
  let b ← W.test "isinstance(_, _concurrent_tee)" [iterable]
  if b = true then do
    let iterator ← W.attr "iterator" iterable
    W.setattr "iterator" self iterator
    let link ← W.attr "link" iterable
    W.setattr "link" self link
    let Lock ← W.call "Lock()" []
    W.setattr "lock" self Lock
    return W.none
  else do
    let iter ← W.call "iter(_)" [iterable]
    W.setattr "iterator" self iter
    W.setattr "link" self (W.lst [W.none, W.none])
    let Lock2 ← W.call "Lock()" []
    W.setattr "lock" self Lock2
    return W.none
/-- does not see the items that the others have got -/
def teeInit_w2 : O × O → M U O O := fun (self, iterable) => do
  let b ← W.test "isinstance(_, _concurrent_tee)" [iterable]
  if b = true then do
    let iterator ← W.attr "iterator" iterable
    W.setattr "iterator" self iterator
    W.setattr "link" self (W.lst [W.none, W.none])
    let lock ← W.attr "lock" iterable
    W.setattr "lock" self lock
    return W.none
  else do
    let iter ← W.call "iter(_)" [iterable]
    W.setattr "iterator" self iter
    W.setattr "link" self (W.lst [W.none, W.none])
    let Lock ← W.call "Lock()" []
    W.setattr "lock" self Lock
    return W.none
/-- does not ask for the iterator -/
def teeInit_w3 : O × O → M U O O := fun (self, iterable) => do
  let b ← W.test "isinstance(_, _concurrent_tee)" [iterable]
  if b = true then do
    let iterator ← W.attr "iterator" iterable
    W.setattr "iterator" self iterator
    let link ← W.attr "link" iterable
    W.setattr "link" self link
    let lock ← W.attr "lock" iterable
    W.setattr "lock" self lock
    return W.none
  else do
    W.setattr "iterator" self iterable
    W.setattr "link" self (W.lst [W.none, W.none])
    let Lock ← W.call "Lock()" []
    W.setattr "lock" self Lock
    return W.none
/-- gives the shared iterator -/
def teeIter_w1 : O → M U O O := fun self => do
  W.attr "iterator" self
/-- gives a new one -/
def teeIter_w2 : O → M U O O := fun self => do
  W.call "_concurrent_tee(_)" [self]
/-- does not ask again when it has the lock, so that an item is lost -/
def teeNext_w1 : O → M U O O := fun self => do
  let link2 ← W.attr "link" self
  let item ← W.call "_[_]" [link2, (W.int 1)]
  let u ← (do
    if W.isNone item = true then do
      let lock ← W.attr "lock" self
      withE W lock fun _ => do
        let iterator ← W.attr "iterator" self
        let next ← W.call "next(_)" [iterator]
        do_ W "_[_] = _" [link2, (W.int 0), next]
        do_ W "_[_] = _" [link2, (W.int 1), (W.lst [W.none, W.none])]
        return ()
    else do
      return ())
  let pr ← W.pair link2
  W.setattr "link" self pr.2
  return pr.1
/-- opens the link before the item is there -/
def teeNext_w2 : O → M U O O := fun self => do
  let link2 ← W.attr "link" self
  let item ← W.call "_[_]" [link2, (W.int 1)]
  let u ← (do
    if W.isNone item = true then do
      let lock ← W.attr "lock" self
      withE W lock fun _ => do
        let item2 ← W.call "_[_]" [link2, (W.int 1)]
        if W.isNone item2 = true then do
          do_ W "_[_] = _" [link2, (W.int 1), (W.lst [W.none, W.none])]
          let iterator ← W.attr "iterator" self
          let next ← W.call "next(_)" [iterator]
          do_ W "_[_] = _" [link2, (W.int 0), next]
          return ()
        else do
          return ()
    else do
      return ())
  let pr ← W.pair link2
  W.setattr "link" self pr.2
  return pr.1
/-- gives the same item again -/
def teeNext_w3 : O → M U O O := fun self => do
  let link2 ← W.attr "link" self
  let item ← W.call "_[_]" [link2, (W.int 1)]
  let u ← (do
    if W.isNone item = true then do
      let lock ← W.attr "lock" self
      withE W lock fun _ => do
        let item2 ← W.call "_[_]" [link2, (W.int 1)]
        if W.isNone item2 = true then do
          let iterator ← W.attr "iterator" self
          let next ← W.call "next(_)" [iterator]
          do_ W "_[_] = _" [link2, (W.int 0), next]
          do_ W "_[_] = _" [link2, (W.int 1), (W.lst [W.none, W.none])]
          return ()
        else do
          return ()
    else do
      return ())
  W.call "_[_]" [link2, (W.int 0)]
end
end PyLean.CoreLibs.ThreadMod
