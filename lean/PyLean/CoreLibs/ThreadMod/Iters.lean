import PyLean.CoreLibs.ThreadMod.Base

/-! Lib/threading.py: `serialize_iterator`, `synchronized_iterator` and `concurrent_tee`, CPython 3.15.2, over the world of steps -/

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

/-- Lib/threading.py:868-870 -/
def serialInit : O × O → M U O O := fun (self, iterable) => do
  let iter ← W.call "iter(_)" [iterable]
  W.setattr "_iterator" self iter
  let Lock ← W.call "Lock()" []
  W.setattr "_lock" self Lock
  return W.none
/-- Lib/threading.py:872-873 -/
def serialIter (W : World U O) : O → M U O O := fun self => do
  return self
/-- Lib/threading.py:875-877 -/
def serialNext : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    W.call "next(_)" [iterator]
/-- Lib/threading.py:879-885 -/
def serialSend : O × O → M U O O := fun (self, value) => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    W.call "_.send(_)" [iterator, value]
/-- Lib/threading.py:887-893 -/
def serialThrow : O × O → M U O O := fun (self, args) => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    W.call "_.throw(*_)" [iterator, args]
/-- Lib/threading.py:895-901 -/
def serialClose : O → M U O O := fun self => do
  let lock ← W.attr "_lock" self
  withE W lock fun _ => do
    let iterator ← W.attr "_iterator" self
    W.call "_.close()" [iterator]
/-- Lib/threading.py:904-934 -/
def synchronizedIterator : O → M U O O := fun func => do
  let wraps ← W.call "from functools import wraps" []
  let val ← W.call "_(_)" [wraps, func]
  W.call "_(_)" [val, (W.clo "inner" [func])]
/-- Lib/threading.py:930-932 -/
def synchronizedIteratorInner : O × O × O → M U O O := fun (func, args, kwargs) => do
  let iterator ← W.call "_(*_, **_)" [func, args, kwargs]
  W.call "serialize_iterator(_)" [iterator]
/-- Lib/threading.py:937-957 -/
def concurrentTee (n : Nat) : O × Option O → M U O O := fun (iterable, num') => do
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
          let concurrent_tee ← W.call "_concurrent_tee(_)" [iterator]
          return (result ++ [concurrent_tee]))
      return (W.tup result2)
/-- Lib/threading.py:963-971 -/
def teeInit : O × O → M U O O := fun (self, iterable) => do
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
    let iter ← W.call "iter(_)" [iterable]
    W.setattr "iterator" self iter
    W.setattr "link" self (W.lst [W.none, W.none])
    let Lock ← W.call "Lock()" []
    W.setattr "lock" self Lock
    return W.none
/-- Lib/threading.py:973-974 -/
def teeIter (W : World U O) : O → M U O O := fun self => do
  return self
/-- Lib/threading.py:976-984 -/
def teeNext : O → M U O O := fun self => do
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
  let pr ← W.pair link2
  W.setattr "link" self pr.2
  return pr.1
end
end PyLean.CoreLibs.ThreadMod
