import PyLean.CoreLibs.SelectMod.Polls

/-! Functions that one could write in place of those of Polls.lean, each with one mistake of meaning. They are refuted in PollsWrong.lean. -/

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

/-- does not call the base class -/
def pollInit_w1 : O → M U O Unit := fun self => do
  let c ← W.call "_._selector_cls()" [self]
  W.setattr "_selector" self c
  return ()
/-- stores the class -/
def pollInit_w2 : O → M U O Unit := fun self => do
  do_ W "super().__init__()" [self]
  let c ← W.attr "_selector_cls" self
  W.setattr "_selector" self c
  return ()
/-- its part `undo` -/
def pollRegister_w1_undo (self : O) (fileobj : O) (e : O) : M U O Unit := do
  let _ := W
  raise e
/-- leaves the key there after an error -/
def pollRegister_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  let m ← maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.register(_, _)" [l, f, m]
    return x) (onAll fun e => do
    pollRegister_w1_undo W self fileobj e
    return x)
/-- takes it out only after an OSError -/
def pollRegister_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  let m ← maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.register(_, _)" [l, f, m]
    return x) (on W "OSError" fun e => do
    undo W self fileobj e
    return x)
/-- its part `maskOf` -/
def pollRegister_w3_maskOf (events : O) (self : O) : M U O O := do
  let a ← W.call "_ & _" [events, (W.int 1)]
  let a ← andAttr W a self ("_EVENT_WRITE")
  let b ← W.call "_ & _" [events, (W.int 2)]
  let b ← andAttr W b self ("_EVENT_READ")
  W.call "_ | _" [a, b]
/-- watches for the two events exchanged -/
def pollRegister_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  let m ← pollRegister_w3_maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.register(_, _)" [l, f, m]
    return x) (onAll fun e => do
    undo W self fileobj e
    return x)
/-- does not tell the lower selector -/
def pollUnregister_w1 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    return x) (on W "OSError" fun e => do
    return x)
/-- lets an OSError go on, so that a closed file cannot be taken out -/
def pollUnregister_w2 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.unregister(_)" [l, f]
    return x) (on W "InterruptedError" fun e => do
    return x)
/-- gives the file object to the lower selector -/
def pollUnregister_w3 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.unregister(_)" [l, fileobj]
    return x) (on W "OSError" fun e => do
    return x)
/-- its part `pollChange` -/
def pollModify_w1_pollChange (self : O) (fileobj : O) (events : O) (x : O) : M U O Unit := do
  let m ← maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    do_ W "_.modify(_, _)" [l, f, m]
    return ()) (onAll fun e => do
    raise e)
/-- does not take it out after an error -/
def pollModify_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← pollKey W self fileobj
  let v ← W.attr "events" x
  let b ← W.test "_ != _" [events, v]
  let u ← (do
    if b = false then do
      return ()
    else do
      pollModify_w1_pollChange W self fileobj events x)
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
/-- its part `pollChange` -/
def pollModify_w2_pollChange (self : O) (fileobj : O) (events : O) (x : O) : M U O Unit := do
  let m ← maskOf W events self
  tryX (do
    let l ← W.attr "_selector" self
    let f ← W.attr "fd" x
    return ()) (onAll fun e => do
    undo W self fileobj e)
/-- does not tell the lower selector the new events -/
def pollModify_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← pollKey W self fileobj
  let v ← W.attr "events" x
  let b ← W.test "_ != _" [events, v]
  let u ← (do
    if b = false then do
      return ()
    else do
      pollModify_w2_pollChange W self fileobj events x)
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
/-- stores new data only together with new events -/
def pollModify_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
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
  let g := b
  if g = false then do
    return x
  else do
    let y ← W.call "_._replace(events=_, data=_)" [x, events, data]
    let d ← W.attr "_fd_to_key" self
    let f ← W.attr "fd" y
    do_ W "_[_] = _" [d, f, y]
    return y
/-- gives the old key after a change -/
def pollModify_w4 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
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
    return x
/-- its part `pollTime` -/
def pollSelect_w1_pollTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    let b ← W.test "_ <= _" [timeout, (W.int 0)]
    if b = true then do
      return (W.int 0)
    else do
      let v ← W.call "_ * _" [timeout, (W.glob "1000.0")]
      W.call "math.floor(_)" [v]
/-- rounds the time down, and returns too early -/
def pollSelect_w1 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← pollSelect_w1_pollTime W timeout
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
/-- its part `pollTime` -/
def pollSelect_w2_pollTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    let b ← W.test "_ <= _" [timeout, (W.int 0)]
    if b = true then do
      return (W.int 0)
    else do
      W.call "math.ceil(_)" [timeout]
/-- gives the seconds as milliseconds -/
def pollSelect_w2 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← pollSelect_w2_pollTime W timeout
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
/-- its part `pollAdd` -/
def pollSelect_w3_pollAdd (self : O) (ready : List O) (x : O) (event : O) : M U O (List O) := do
  let a ← offBit W event self ("_EVENT_READ") 2
  let b ← offBit W event self ("_EVENT_READ") 1
  let e ← W.call "_ | _" [a, b]
  addReady W ready x e
/-- gives a hang-up only as a write event -/
def pollSelect_w3 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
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
        pollSelect_w3_pollAdd W self l x p.2
    return (W.lst l)
/-- takes a number that is not registered for an error -/
def pollSelect_w4 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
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
        fail W "KeyError" (cs "not registered")
      else do
        pollAdd W self l x p.2
    return (W.lst l)
/-- gives the selector itself -/
def epollFileno_w1 : O → M U O O := fun self => do
  let l ← W.attr "_selector" self
  return l
/-- asks itself -/
def epollFileno_w2 : O → M U O O := fun self => do
  W.call "_.fileno()" [self]
/-- asks for 0 events when nothing is registered, which is an error -/
def epollSelect_w1 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← epollTime W timeout
  let d ← W.attr "_fd_to_key" self
  let m ← W.num "len(_)" [d]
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
/-- its part `epollTime` -/
def epollSelect_w2_epollTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return (W.int 1)
  else do
    let b ← W.test "_ <= _" [timeout, (W.int 0)]
    if b = true then do
      return (W.int 0)
    else do
      let v ← W.call "_ * _" [timeout, (W.glob "1000.0")]
      let v ← W.call "math.ceil(_)" [v]
      W.call "_ * _" [v, (W.glob "0.001")]
/-- waits a second, not for ever, without a timeout -/
def epollSelect_w2 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← epollSelect_w2_epollTime W timeout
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
/-- its part `epollTime` -/
def epollSelect_w3_epollTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return (W.int (-1))
  else do
    let b ← W.test "_ <= _" [timeout, (W.int 0)]
    if b = true then do
      return (W.int 0)
    else do
      let v ← W.call "_ * _" [timeout, (W.glob "1000.0")]
      let v ← W.call "math.ceil(_)" [v]
      return v
/-- gives the milliseconds, as `poll` has them -/
def epollSelect_w3 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← epollSelect_w3_epollTime W timeout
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
/-- its part `epollAdd` -/
def epollSelect_w4_epollAdd (ready : List O) (x : O) (event : O) : M U O (List O) := do
  let a ← offGlob W event ("_NOT_EPOLLIN") 1
  let b ← offGlob W event ("_NOT_EPOLLOUT") 2
  let e ← W.call "_ | _" [a, b]
  addReady W ready x e
/-- exchanges reading and writing -/
def epollSelect_w4 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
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
        epollSelect_w4_epollAdd W l x p.2
    return (W.lst l)
/-- its part `closeBoth` -/
def epollClose_w1_closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "super().close()" [self]
  return ()
/-- leaves the descriptor of the lower selector open -/
def epollClose_w1 : O → M U O Unit := fun self => do
  epollClose_w1_closeBoth W self
/-- its part `closeBoth` -/
def epollClose_w2_closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "_.close()" [l]
  return ()
/-- keeps the keys -/
def epollClose_w2 : O → M U O Unit := fun self => do
  epollClose_w2_closeBoth W self
/-- gives the selector itself -/
def devpollFileno_w1 : O → M U O O := fun self => do
  let l ← W.attr "_selector" self
  return l
/-- asks itself -/
def devpollFileno_w2 : O → M U O O := fun self => do
  W.call "_.fileno()" [self]
/-- its part `closeBoth` -/
def devpollClose_w1_closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "super().close()" [self]
  return ()
/-- leaves the descriptor of the lower selector open -/
def devpollClose_w1 : O → M U O Unit := fun self => do
  devpollClose_w1_closeBoth W self
/-- its part `closeBoth` -/
def devpollClose_w2_closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "_.close()" [l]
  return ()
/-- keeps the keys -/
def devpollClose_w2 : O → M U O Unit := fun self => do
  devpollClose_w2_closeBoth W self
/-- begins with one event -/
def queueInit_w1 : O → M U O Unit := fun self => do
  do_ W "super().__init__()" [self]
  let q ← W.call "select.kqueue()" []
  W.setattr "_selector" self q
  W.setattr "_max_events" self (W.int 1)
  return ()
/-- does not call the base class -/
def queueInit_w2 : O → M U O Unit := fun self => do
  let q ← W.call "select.kqueue()" []
  W.setattr "_selector" self q
  W.setattr "_max_events" self (W.int 0)
  return ()
/-- gives the selector itself -/
def queueFileno_w1 : O → M U O O := fun self => do
  let l ← W.attr "_selector" self
  return l
/-- asks itself -/
def queueFileno_w2 : O → M U O O := fun self => do
  W.call "_.fileno()" [self]
/-- its part `undo` -/
def queueRegister_w1_undo (self : O) (fileobj : O) (e : O) : M U O Unit := do
  let _ := W
  raise e
/-- leaves the key there after an error -/
def queueRegister_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  tryX (do
    addEvent W self x events 1 ("select.KQ_FILTER_READ")
    addEvent W self x events 2 ("select.KQ_FILTER_WRITE")
    return x) (onAll fun e => do
    queueRegister_w1_undo W self fileobj e
    return x)
/-- its part `addEvent` -/
def queueRegister_w2_addEvent (self : O) (x : O) (events : O) (bit : Int) (filter : String) : M U O Unit := do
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
    return ()
/-- does not count the events -/
def queueRegister_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  tryX (do
    queueRegister_w2_addEvent W self x events 1 ("select.KQ_FILTER_READ")
    queueRegister_w2_addEvent W self x events 2 ("select.KQ_FILTER_WRITE")
    return x) (onAll fun e => do
    undo W self fileobj e
    return x)
/-- adds the read filter for both -/
def queueRegister_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  tryX (do
    addEvent W self x events 1 ("select.KQ_FILTER_READ")
    addEvent W self x events 2 ("select.KQ_FILTER_READ")
    return x) (onAll fun e => do
    undo W self fileobj e
    return x)
/-- leaves the write filter there -/
def queueUnregister_w1 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  delEvent W self x 1 ("select.KQ_FILTER_READ")
  return x
/-- its part `delEvent` -/
def queueUnregister_w2_delEvent (self : O) (x : O) (bit : Int) (filter : String) : M U O Unit := do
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
      return ()) (on W "InterruptedError" fun e => do
      return ())
/-- lets an OSError go on, so that a closed file cannot be taken out -/
def queueUnregister_w2 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  queueUnregister_w2_delEvent W self x 1 ("select.KQ_FILTER_READ")
  queueUnregister_w2_delEvent W self x 2 ("select.KQ_FILTER_WRITE")
  return x
/-- its part `delEvent` -/
def queueUnregister_w3_delEvent (self : O) (x : O) (bit : Int) (filter : String) : M U O Unit := do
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
    tryX (do
      let l ← W.attr "_selector" self
      do_ W "_.control(_, _, _)" [l, (W.lst [q]), (W.int 0), (W.int 0)]
      return ()) (on W "OSError" fun e => do
      return ())
/-- does not count down -/
def queueUnregister_w3 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  queueUnregister_w3_delEvent W self x 1 ("select.KQ_FILTER_READ")
  queueUnregister_w3_delEvent W self x 2 ("select.KQ_FILTER_WRITE")
  return x
/-- asks for 0 events when nothing is registered, so that the timeout is ignored -/
def queueSelect_w1 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← maxTime W timeout
  let m ← W.attr "_max_events" self
  let b ← W.truth m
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
/-- exchanges reading and writing -/
def queueSelect_w2 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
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
        let a ← flagInt W v ("select.KQ_FILTER_READ") 2
        let b ← flagInt W v ("select.KQ_FILTER_WRITE") 1
        let e ← W.call "_ | _" [a, b]
        addReady W l x e
    return (W.lst l)
/-- its part `maxTime` -/
def queueSelect_w3_maxTime (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    return timeout
/-- passes a negative timeout on -/
def queueSelect_w3 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← queueSelect_w3_maxTime W timeout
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
/-- its part `closeBoth` -/
def queueClose_w1_closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "super().close()" [self]
  return ()
/-- leaves the descriptor of the queue open -/
def queueClose_w1 : O → M U O Unit := fun self => do
  queueClose_w1_closeBoth W self
/-- its part `closeBoth` -/
def queueClose_w2_closeBoth (self : O) : M U O Unit := do
  let l ← W.attr "_selector" self
  do_ W "_.close()" [l]
  return ()
/-- keeps the keys -/
def queueClose_w2 : O → M U O Unit := fun self => do
  queueClose_w2_closeBoth W self
/-- only looks whether the name is there -/
def canUse_w1 : O → M U O O := fun method => do
  let c ← W.call "getattr(_, _, _)" [(W.glob "select"), method, W.none]
  if W.isNone c = true then do
    return (W.bool false)
  else do
    tryX (do
      return (W.bool true)) (on W "OSError" fun e => do
      return (W.bool false))
/-- closes a poll object, which has no `close` -/
def canUse_w2 : O → M U O O := fun method => do
  let c ← W.call "getattr(_, _, _)" [(W.glob "select"), method, W.none]
  if W.isNone c = true then do
    return (W.bool false)
  else do
    tryX (do
      let o ← W.call "_()" [c]
      let b ← W.test "_ == _" [method, (W.s "poll")]
      if b = true then do
        do_ W "_.close()" [o]
        return (W.bool true)
      else do
        do_ W "_.close()" [o]
        return (W.bool true)) (on W "OSError" fun e => do
      return (W.bool false))
/-- leaves the new descriptor open -/
def canUse_w3 : O → M U O O := fun method => do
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
        return (W.bool true)) (on W "OSError" fun e => do
      return (W.bool false))
/-- lets an OSError go on -/
def canUse_w4 : O → M U O O := fun method => do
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
        return (W.bool true)) (on W "InterruptedError" fun e => do
      return (W.bool false))
/-- takes `poll` before `epoll` -/
def chooseDefault_w1 : Unit → M U O O := fun _ => do
  let b ← W.call "_can_use(_)" [(W.s "kqueue")]
  let b ← W.truth b
  if b = true then do
    return (W.glob "KqueueSelector")
  else do
    let b ← W.call "_can_use(_)" [(W.s "poll")]
    let b ← W.truth b
    if b = true then do
      return (W.glob "PollSelector")
    else do
      let b ← W.call "_can_use(_)" [(W.s "devpoll")]
      let b ← W.truth b
      if b = true then do
        return (W.glob "DevpollSelector")
      else do
        let b ← W.call "_can_use(_)" [(W.s "epoll")]
        let b ← W.truth b
        if b = true then do
          return (W.glob "EpollSelector")
        else do
          return (W.glob "SelectSelector")
/-- takes the last one that can be used for nothing, and `select` always -/
def chooseDefault_w2 : Unit → M U O O := fun _ => do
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
          return (W.glob "SelectSelector")
        else do
          return (W.glob "SelectSelector")
/-- does not ask for `kqueue` -/
def chooseDefault_w3 : Unit → M U O O := fun _ => do
  if false = true then do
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
