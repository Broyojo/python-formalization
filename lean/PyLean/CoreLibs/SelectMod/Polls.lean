import PyLean.CoreLibs.SelectMod.Base
import PyLean.CoreLibs.SelectMod.Maps

/-! Lib/selectors.py:330-604, CPython 3.15.2: the selectors over `poll`, `epoll`, `devpoll` and `kqueue`, `_can_use` and the choice of `DefaultSelector`, over the world of steps -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/selectors.py:336-338 -/
def pollInit : O → M U O Unit := fun self => do
  do_ W "super().__init__()" [self]
  let c ← W.call "_._selector_cls()" [self]
  W.setattr "_selector" self c
  return ()
/-- `v and self.<name>`: the value itself if it is false, else the attribute -/
def andAttr (v : O) (self : O) (name : String) : M U O O := do
  let b ← W.truth v
  if b = true then do
    W.attr name self
  else do
    return v
/-- `(events & 1 and self._EVENT_READ) | (events & 2 and self._EVENT_WRITE)`: for a bit that is there, the number of the lower selector for it -/
def maskOf (events : O) (self : O) : M U O O := do
  let a ← W.call "_ & _" [events, (W.int 1)]
  let a ← andAttr W a self ("_EVENT_READ")
  let b ← W.call "_ & _" [events, (W.int 2)]
  let b ← andAttr W b self ("_EVENT_WRITE")
  W.call "_ | _" [a, b]
/-- `unregister` of the base class, and then the exception goes on. -/
def undo (self : O) (fileobj : O) (e : O) : M U O Unit := do
  do_ W "super().unregister(_)" [self, fileobj]
  raise e
/-- Lib/selectors.py:340-349 -/
def pollRegister : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  let m ← maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.register(_, _)" [l, f, m]
    return x) (onAll fun e => do
    undo W self fileobj e
    return x)
/-- Lib/selectors.py:351-359 -/
def pollUnregister : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.unregister(_)" [l, f]
    return x) (on W "OSError" fun e => do
    return x)
/-- The item of `_fd_to_key` for the number of `_fileobj_lookup(fileobj)`; a KeyError of these steps becomes the KeyError `<repr of the file object> is not registered` without a cause. -/
def pollKey (self : O) (fileobj : O) : M U O O := do
  tryX (do
    let d ← W.attr "_fd_to_key" self
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    W.call "_[_]" [d, fd]) (on W "KeyError" fun e => do
    let t ← W.repr fileobj
    noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- `modify(key.fd, <the numbers for the events>)` of the lower selector; after any exception of it, `unregister` of the base class, and the exception goes on. -/
def pollChange (self : O) (fileobj : O) (events : O) (x : O) : M U O Unit := do
  let m ← maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.modify(_, _)" [l, f, m]
    return ()) (onAll fun e => do
    undo W self fileobj e)
/-- Lib/selectors.py:361-383 -/
def pollModify : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← pollKey W self fileobj
  let v ← W.attr "events" x
  let b ← W.test "_ != _" [events, v]
  let u ← (do
    if b = false then do
      return ()
    else do
      pollChange W self fileobj events x)
  let v ← W.attr "data" x
  let c ← W.test "_ != _" [data, v]
  let g := (b || c)
  if g = false then do
    return x
  else do
    let y ← W.call "_._replace(events=_, data=_)" [x, events, data]
    let d ← W.attr "_fd_to_key" self
    let f ← W.attr "fd" y
    do_ W "_[_] = _" [d, f, y]
    return y
/-- None if it is None; 0 if it is at most 0; else `math.ceil(timeout * 1e3)`, the milliseconds, rounded up -/
def pollTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    let b ← W.test "_ <= _" [timeout, (W.int 0)]
    if b = true then do
      return (W.int 0)
    else do
      let v ← W.call "_ * _" [timeout, (W.glob "1000.0")]
      W.call "math.ceil(_)" [v]
/-- `event & ~self.<name> and n` -/
def offBit (event : O) (self : O) (name : String) (n : Int) : M U O O := do
  let a ← W.attr name self
  let a ← W.call "~_" [a]
  let v ← W.call "_ & _" [event, a]
  let b ← W.truth v
  if b = true then do
    return (W.int n)
  else do
    return v
/-- The key with those of the events that are in `key.events`, at the end of the list: 2 is there if the event has a bit that is not in `_EVENT_READ`, and 1 if it has one that is not in `_EVENT_WRITE`. -/
def pollAdd (self : O) (ready : List O) (x : O) (event : O) : M U O (List O) := do
  let a ← offBit W event self ("_EVENT_READ") 2
  let b ← offBit W event self ("_EVENT_WRITE") 1
  let e ← W.call "_ | _" [a, b]
  addReady W ready x e
/-- Lib/selectors.py:385-409 -/
def pollSelect (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← pollTime W timeout
  let r ← (tryX (do
    let l ← W.attr "_selector" self
    let p ← W.call "_.poll(_)" [l, t]
    return (true, p)) (on W "InterruptedError" fun e => do
    return (false, W.none)))
  if r.1 = false then do
    return (W.lst [])
  else do
    let d ← W.attr "_fd_to_key" self
    let g ← W.attr "get" d
    let l ← over W n r.2 ([] : List O) fun l i => do
      let p ← W.pair i
      let x ← W.call "_(_)" [g, p.1]
      let b ← W.truth x
      if b = false then do
        return l
      else do
        pollAdd W self l x p.2
    return (W.lst l)
/-- Lib/selectors.py:432-433 -/
def epollFileno : O → M U O O := fun self => do
  let l ← W.attr "_selector" self
  W.call "_.fileno()" [l]
/-- -1 if it is None; 0 if it is at most 0; else `math.ceil(timeout * 1e3) * 1e-3`, the seconds, rounded up to a millisecond -/
def epollTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return (W.int (-1))
  else do
    let b ← W.test "_ <= _" [timeout, (W.int 0)]
    if b = true then do
      return (W.int 0)
    else do
      let v ← W.call "_ * _" [timeout, (W.glob "1000.0")]
      let v ← W.call "math.ceil(_)" [v]
      W.call "_ * _" [v, (W.glob "0.001")]
/-- `event & <name> and n` -/
def offGlob (event : O) (name : String) (n : Int) : M U O O := do
  let v ← W.call "_ & _" [event, (W.glob name)]
  let b ← W.truth v
  if b = true then do
    return (W.int n)
  else do
    return v
/-- The key with those of the events that are in `key.events`, at the end of the list: 2 is there if the event has a bit that is not EPOLLIN, and 1 if it has one that is not EPOLLOUT. -/
def epollAdd (ready : List O) (x : O) (event : O) : M U O (List O) := do
  let a ← offGlob W event ("_NOT_EPOLLIN") 2
  let b ← offGlob W event ("_NOT_EPOLLOUT") 1
  let e ← W.call "_ | _" [a, b]
  addReady W ready x e
/-- Lib/selectors.py:435-463 -/
def epollSelect (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← epollTime W timeout
  let d ← W.attr "_fd_to_key" self
  let m ← W.num "len(_)" [d]
  let m := if m = 0 then (1 : Int) else m
  let r ← (tryX (do
    let l ← W.attr "_selector" self
    let p ← W.call "_.poll(_, _)" [l, t, (W.int m)]
    return (true, p)) (on W "InterruptedError" fun e => do
    return (false, W.none)))
  if r.1 = false then do
    return (W.lst [])
  else do
    let d ← W.attr "_fd_to_key" self
    let l ← over W n r.2 ([] : List O) fun l i => do
      let p ← W.pair i
      let x ← W.call "_.get(_)" [d, p.1]
      let b ← W.truth x
      if b = false then do
        return l
      else do
        epollAdd W l x p.2
    return (W.lst l)
/-- `close()` of `_selector`, and then `close` of the base class. After an exception of the first the second is not called. -/
def closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "_.close()" [l]
  do_ W "super().close()" [self]
  return ()
/-- Lib/selectors.py:465-467 -/
def epollClose : O → M U O Unit := fun self => do
  closeBoth W self
/-- Lib/selectors.py:478-479 -/
def devpollFileno : O → M U O O := fun self => do
  let l ← W.attr "_selector" self
  W.call "_.fileno()" [l]
/-- Lib/selectors.py:481-483 -/
def devpollClose : O → M U O Unit := fun self => do
  closeBoth W self
/-- Lib/selectors.py:491-494 -/
def queueInit : O → M U O Unit := fun self => do
  do_ W "super().__init__()" [self]
  let q ← W.call "select.kqueue()" []
  W.setattr "_selector" self q
  W.setattr "_max_events" self (W.int 0)
  return ()
/-- Lib/selectors.py:496-497 -/
def queueFileno : O → M U O O := fun self => do
  let l ← W.attr "_selector" self
  W.call "_.fileno()" [l]
/-- If the bit is in the events: a `kevent` of `key.fd`, the filter and KQ_EV_ADD, `control` of the queue with the list of it, 0 and 0, and then `_max_events` grows by 1. -/
def addEvent (self : O) (x : O) (events : O) (bit : Int) (filter : String) : M U O Unit := do
  let v ← W.call "_ & _" [events, (W.int bit)]
  let b ← W.truth v
  if b = false then do
    return ()
  else do
    let f ← W.attr "fd" x
    let q ← W.call "select.kevent(_, _, _)" [f, (W.glob filter), (W.glob "select.KQ_EV_ADD")]
    let l ← W.attr "_selector" self
    do_ W "_.control(_, _, _)" [l, (W.lst [q]), (W.int 0), (W.int 0)]
    let m ← W.attr "_max_events" self
    let m ← W.call "_ += _" [m, (W.int 1)]
    W.setattr "_max_events" self m
    return ()
/-- Lib/selectors.py:499-515 -/
def queueRegister : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  tryX (do
    addEvent W self x events 1 ("select.KQ_FILTER_READ")
    addEvent W self x events 2 ("select.KQ_FILTER_WRITE")
    return x) (onAll fun e => do
    undo W self fileobj e
    return x)
/-- If the bit is in `key.events`: a `kevent` of `key.fd`, the filter and KQ_EV_DELETE; `_max_events` gets less by 1; `control` of the queue with the list of it, 0 and 0, where an OSError is ignored. -/
def delEvent (self : O) (x : O) (bit : Int) (filter : String) : M U O Unit := do
  let v ← W.attr "events" x
  let v ← W.call "_ & _" [v, (W.int bit)]
  let b ← W.truth v
  if b = false then do
    return ()
  else do
    let f ← W.attr "fd" x
    let q ← W.call "select.kevent(_, _, _)" [f, (W.glob filter), (W.glob "select.KQ_EV_DELETE")]
    let m ← W.attr "_max_events" self
    let m ← W.call "_ -= _" [m, (W.int 1)]
    W.setattr "_max_events" self m
    tryX (do
      let l ← W.attr "_selector" self
      do_ W "_.control(_, _, _)" [l, (W.lst [q]), (W.int 0), (W.int 0)]
      return ()) (on W "OSError" fun e => do
      return ())
/-- Lib/selectors.py:517-538 -/
def queueUnregister : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  delEvent W self x 1 ("select.KQ_FILTER_READ")
  delEvent W self x 2 ("select.KQ_FILTER_WRITE")
  return x
/-- `flag == <filter> and n` -/
def flagInt (flag : O) (filter : String) (n : Int) : M U O O := do
  let v ← W.call "_ == _" [flag, (W.glob filter)]
  let b ← W.truth v
  if b = true then do
    return (W.int n)
  else do
    return v
/-- None if it is None, else `max(timeout, 0)` -/
def maxTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    W.call "max(_, _)" [timeout, (W.int 0)]
/-- Lib/selectors.py:540-561 -/
def queueSelect (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← maxTime W timeout
  let m ← W.attr "_max_events" self
  let b ← W.truth m
  let m := if b = true then m else W.int 1
  let r ← (tryX (do
    let l ← W.attr "_selector" self
    let p ← W.call "_.control(_, _, _)" [l, W.none, m, t]
    return (true, p)) (on W "InterruptedError" fun e => do
    return (false, W.none)))
  if r.1 = false then do
    return (W.lst [])
  else do
    let d ← W.attr "_fd_to_key" self
    let g ← W.attr "get" d
    let l ← over W n r.2 ([] : List O) fun l i => do
      let f ← W.attr "ident" i
      let v ← W.attr "filter" i
      let x ← W.call "_(_)" [g, f]
      let b ← W.truth x
      if b = false then do
        return l
      else do
        let a ← flagInt W v ("select.KQ_FILTER_READ") 1
        let b ← flagInt W v ("select.KQ_FILTER_WRITE") 2
        let e ← W.call "_ | _" [a, b]
        addReady W l x e
    return (W.lst l)
/-- Lib/selectors.py:563-565 -/
def queueClose : O → M U O Unit := fun self => do
  closeBoth W self
/-- Lib/selectors.py:568-588 -/
def canUse : O → M U O O := fun method => do
  let c ← W.call "getattr(_, _, _)" [(W.glob "select"), method, W.none]
  if W.isNone c = true then do
    return (W.bool false)
  else do
    tryX (do
      let o ← W.call "_()" [c]
      let b ← W.test "_ == _" [method, (W.s "poll")]
      if b = true then do
        do_ W "_.poll(_)" [o, (W.int 0)]
        return (W.bool true)
      else do
        do_ W "_.close()" [o]
        return (W.bool true)) (on W "OSError" fun e => do
      return (W.bool false))
/-- Lib/selectors.py:595-604 -/
def chooseDefault : Unit → M U O O := fun _ => do
  let b ← W.call "_can_use(_)" [(W.s "kqueue")]
  let b ← W.truth b
  if b = true then do
    return (W.glob "KqueueSelector")
  else do
    let b ← W.call "_can_use(_)" [(W.s "epoll")]
    let b ← W.truth b
    if b = true then do
      return (W.glob "EpollSelector")
    else do
      let b ← W.call "_can_use(_)" [(W.s "devpoll")]
      let b ← W.truth b
      if b = true then do
        return (W.glob "DevpollSelector")
      else do
        let b ← W.call "_can_use(_)" [(W.s "poll")]
        let b ← W.truth b
        if b = true then do
          return (W.glob "PollSelector")
        else do
          return (W.glob "SelectSelector")
end
end PyLean.CoreLibs.SelectMod
