import PyLean.CoreLibs.SelectMod.Base

/-! Lib/selectors.py:21-327, CPython 3.15.2: the number of a file object, the mapping, the two base classes and `SelectSelector`, over the world of steps -/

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

/-- `raise e from None` -/
def noCause (e : O) : M U O O := do
  W.setattr "__cause__" e W.none
  raise e
/-- Lib/selectors.py:21-43 -/
def fileobjToFd : O → M U O O := fun fileobj => do
  let b ← W.test "isinstance(_, int)" [fileobj]
  let fd ← (do
    if b = true then do
      return fileobj
    else do
      tryX (do
        let x ← W.call "_.fileno()" [fileobj]
        W.call "int(_)" [x]) (onAny W ["AttributeError", "TypeError", "ValueError"] fun e => do
        let t ← W.repr fileobj
        noCause W (W.exc "ValueError" [W.str (cs "Invalid file object: " ++ t)])))
  let b ← W.test "_ < _" [fd, (W.int 0)]
  if b = true then do
    let t ← W.text fd
    raise (W.exc "ValueError" [(W.str (cs "Invalid file descriptor: " ++ t))])
  else do
    return fd
/-- Lib/selectors.py:63-64 -/
def mapInit : O × O → M U O Unit := fun (self, selector) => do
  W.setattr "_selector" self selector
  return ()
/-- Lib/selectors.py:66-67 -/
def mapLen : O → M U O O := fun self => do
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let n ← W.num "len(_)" [d]
  return (W.int n)
/-- Lib/selectors.py:69-71 -/
def mapGet : O × O × Option O → M U O O := fun (self, fileobj, default') => do
  let default := default'.getD W.none
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  W.call "_.get(_, _)" [d, fd, default]
/-- Lib/selectors.py:73-78 -/
def mapItem : O × O → M U O O := fun (self, fileobj) => do
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let x ← W.call "_.get(_)" [d, fd]
  if W.isNone x = true then do
    let t ← W.repr fileobj
    raise (W.exc "KeyError" [(W.str (t ++ cs " is not registered"))])
  else do
    return x
/-- Lib/selectors.py:80-81 -/
def mapIter : O → M U O O := fun self => do
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  W.call "iter(_)" [d]
/-- Lib/selectors.py:100-120 -/
def baseRegister : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  raise (W.exc "NotImplementedError" [])
/-- Lib/selectors.py:123-139 -/
def baseUnregister : O × O → M U O O := fun (self, fileobj) => do
  raise (W.exc "NotImplementedError" [])
/-- Lib/selectors.py:141-156 -/
def baseModify : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  do_ W "_.unregister(_)" [self, fileobj]
  W.call "_.register(_, _, _)" [self, fileobj, events, data]
/-- Lib/selectors.py:159-175 -/
def baseSelect : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  raise (W.exc "NotImplementedError" [])
/-- Lib/selectors.py:177-182 -/
def baseClose : O → M U O O := fun self => do
  return W.none
/-- Lib/selectors.py:184-196 -/
def baseGetKey : O × O → M U O O := fun (self, fileobj) => do
  let m ← W.call "_.get_map()" [self]
  if W.isNone m = true then do
    fail W "RuntimeError" (cs "Selector is closed")
  else do
    tryX (do
      W.call "_[_]" [m, fileobj]) (on W "KeyError" fun e => do
      let t ← W.repr fileobj
      noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- Lib/selectors.py:199-201 -/
def baseGetMap : O → M U O O := fun self => do
  raise (W.exc "NotImplementedError" [])
/-- Lib/selectors.py:203-204 -/
def baseEnter : O → M U O O := fun self => do
  let _ := W
  return self
/-- Lib/selectors.py:206-207 -/
def baseExit : O × O → M U O O := fun (self, args) => do
  do_ W "_.close()" [self]
  return W.none
/-- Lib/selectors.py:213-217 -/
def implInit : O → M U O Unit := fun self => do
  let d ← W.call "{}" []
  W.setattr "_fd_to_key" self d
  let m ← W.call "_SelectorMapping(_)" [self]
  W.setattr "_map" self m
  return ()
/-- Is there a key whose `fileobj` is the file object itself, and the `fd` of the first one -/
def findKey (n : Nat) (self : O) (fileobj : O) : M U O (Bool × O) := do
  let d ← W.attr "_fd_to_key" self
  let v ← W.call "_.values()" [d]
  let r ← overE W n v () (fun u x => do
    let o ← W.attr "fileobj" x
    if W.same o fileobj = true then do
      let f ← W.attr "fd" x
      return .inr (true, f)
    else do
      return .inl ()) (fun _ => (false, W.none))
  return r
/-- Lib/selectors.py:219-236 -/
def implLookup (n : Nat) : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    W.call "_fileobj_to_fd(_)" [fileobj]) (on W "ValueError" fun e => do
    let r ← findKey W n self fileobj
    if r.1 = true then do
      return r.2
    else do
      raise e)
/-- Are the events false, or is there another bit than 1 and 2 in them? -/
def badEvents (events : O) : M U O Bool := do
  let b ← W.truth events
  if b = false then do
    return true
  else do
    let x ← W.call "_ & _" [events, (W.int (-4))]
    W.truth x
/-- Lib/selectors.py:238-249 -/
def implRegister : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let b ← badEvents W events
  if b = true then do
    let t ← W.repr events
    raise (W.exc "ValueError" [(W.str (cs "Invalid events: " ++ t))])
  else do
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    let x ← W.call "SelectorKey(_, _, _, _)" [fileobj, fd, events, data]
    let f ← W.attr "fd" x
    let d ← W.attr "_fd_to_key" self
    let b ← W.test "_ in _" [f, d]
    if b = true then do
      let f ← W.attr "fd" x
      let t ← W.repr fileobj
      let u ← W.text f
      raise (W.exc "KeyError" [(W.str (t ++ cs " (FD " ++ u ++ cs ") is already registered"))])
    else do
      let d ← W.attr "_fd_to_key" self
      let f ← W.attr "fd" x
      do_ W "_[_] = _" [d, f, x]
      return x
/-- Lib/selectors.py:251-256 -/
def implUnregister : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    let d ← W.attr "_fd_to_key" self
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    W.call "_.pop(_)" [d, fd]) (on W "KeyError" fun e => do
    let t ← W.repr fileobj
    noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- The item of `_fd_to_key` for the number of `_fileobj_lookup(fileobj)`; a KeyError of these steps becomes the KeyError `<repr of the file object> is not registered` without a cause. -/
def keyOf (self : O) (fileobj : O) : M U O O := do
  tryX (do
    let d ← W.attr "_fd_to_key" self
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    W.call "_[_]" [d, fd]) (on W "KeyError" fun e => do
    let t ← W.repr fileobj
    noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- `_fd_to_key[key.fd] = key`; the result is the key. -/
def storeKey (self : O) (x : O) : M U O O := do
  let d ← W.attr "_fd_to_key" self
  let f ← W.attr "fd" x
  do_ W "_[_] = _" [d, f, x]
  return x
/-- Lib/selectors.py:258-270 -/
def implModify : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← keyOf W self fileobj
  let v ← W.attr "events" x
  let b ← W.test "_ != _" [events, v]
  if b = true then do
    do_ W "_.unregister(_)" [self, fileobj]
    W.call "_.register(_, _, _)" [self, fileobj, events, data]
  else do
    let v ← W.attr "data" x
    let b ← W.test "_ != _" [data, v]
    if b = false then do
      return x
    else do
      let y ← W.call "_._replace(data=_)" [x, data]
      storeKey W self y
/-- Lib/selectors.py:272-274 -/
def implClose : O → M U O Unit := fun self => do
  let d ← W.attr "_fd_to_key" self
  do_ W "_.clear()" [d]
  W.setattr "_map" self W.none
  return ()
/-- Lib/selectors.py:276-277 -/
def implGetMap : O → M U O O := fun self => do
  W.attr "_map" self
/-- Lib/selectors.py:284-287 -/
def selInit : O → M U O Unit := fun self => do
  do_ W "super().__init__()" [self]
  let a ← W.call "set()" []
  W.setattr "_readers" self a
  let b ← W.call "set()" []
  W.setattr "_writers" self b
  return ()
/-- If the bit is in the events, `key.fd` is added to the set. -/
def addFor (self : O) (x : O) (events : O) (bit : O) (name : String) : M U O Unit := do
  let v ← W.call "_ & _" [events, bit]
  let b ← W.truth v
  if b = false then do
    return ()
  else do
    let l ← W.attr name self
    let f ← W.attr "fd" x
    do_ W "_.add(_)" [l, f]
    return ()
/-- Lib/selectors.py:289-295 -/
def selRegister : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  addFor W self x events (W.int 1) ("_readers")
  addFor W self x events (W.int 2) ("_writers")
  return x
/-- Lib/selectors.py:297-301 -/
def selUnregister : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  let l ← W.attr "_readers" self
  let f ← W.attr "fd" x
  do_ W "_.discard(_)" [l, f]
  let l ← W.attr "_writers" self
  let f ← W.attr "fd" x
  do_ W "_.discard(_)" [l, f]
  return x
/-- None if it is None, else `max(timeout, 0)` -/
def atLeast0 (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    W.call "max(_, _)" [timeout, (W.int 0)]
/-- `b and n`: False, or the number -/
def andInt (b : Bool) (n : Int) : M U O O := do
  if b = true then do
    return (W.int n)
  else do
    return (W.bool false)
/-- The key with those of the events that are in `key.events`, at the end of the list -/
def addReady (ready : List O) (x : O) (events : O) : M U O (List O) := do
  let v ← W.attr "events" x
  let m ← W.call "_ & _" [events, v]
  return (ready ++ [W.tup [x, m]])
/-- Lib/selectors.py:310-327 -/
def selSelect (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← atLeast0 W timeout
  let r ← (tryX (do
    let a ← W.attr "_readers" self
    let b ← W.attr "_writers" self
    let l ← W.call "_._select(_, _, _, _)" [self, a, b, (W.lst []), t]
    let p ← W.triple l
    return (true, p)) (on W "InterruptedError" fun e => do
    return (false, (W.none, W.none, W.none))))
  if r.1 = false then do
    return (W.lst [])
  else do
    let p := r.2
    let r ← W.call "frozenset(_)" [p.1]
    let w ← W.call "frozenset(_)" [p.2.1]
    let u ← W.call "_ | _" [r, w]
    let d ← W.attr "_fd_to_key" self
    let g ← W.attr "get" d
    let l ← over W n u ([] : List O) fun l fd => do
      let x ← W.call "_(_)" [g, fd]
      let b ← W.truth x
      if b = false then do
        return l
      else do
        let b ← W.test "_ in _" [fd, r]
        let i ← andInt W b 1
        let b ← W.test "_ in _" [fd, w]
        let o ← andInt W b 2
        let e ← W.call "_ | _" [i, o]
        addReady W l x e
    return (W.lst l)
end
end PyLean.CoreLibs.SelectMod
