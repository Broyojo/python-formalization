import PyLean.CoreLibs.SelectMod.Maps

/-! Functions that one could write in place of those of Maps.lean, each with one mistake of meaning. They are refuted in MapsWrong.lean. -/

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

/-- takes a negative number -/
def fileobjToFd_w1 : O → M U O O := fun fileobj => do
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
  let b ← W.test "_ < _" [fd, (W.int (-1))]
  if b = true then do
    let t ← W.text fd
    raise (W.exc "ValueError" [(W.str (cs "Invalid file descriptor: " ++ t))])
  else do
    return fd
/-- lets a TypeError go on, as that of a `fileno` that gives None -/
def fileobjToFd_w2 : O → M U O O := fun fileobj => do
  let b ← W.test "isinstance(_, int)" [fileobj]
  let fd ← (do
    if b = true then do
      return fileobj
    else do
      tryX (do
        let x ← W.call "_.fileno()" [fileobj]
        W.call "int(_)" [x]) (onAny W ["AttributeError", "ValueError"] fun e => do
        let t ← W.repr fileobj
        noCause W (W.exc "ValueError" [W.str (cs "Invalid file object: " ++ t)])))
  let b ← W.test "_ < _" [fd, (W.int 0)]
  if b = true then do
    let t ← W.text fd
    raise (W.exc "ValueError" [(W.str (cs "Invalid file descriptor: " ++ t))])
  else do
    return fd
/-- gives what `fileno()` gives, without `int` -/
def fileobjToFd_w3 : O → M U O O := fun fileobj => do
  let b ← W.test "isinstance(_, int)" [fileobj]
  let fd ← (do
    if b = true then do
      return fileobj
    else do
      tryX (do
        let x ← W.call "_.fileno()" [fileobj]
        return x) (onAny W ["AttributeError", "TypeError", "ValueError"] fun e => do
        let t ← W.repr fileobj
        noCause W (W.exc "ValueError" [W.str (cs "Invalid file object: " ++ t)])))
  let b ← W.test "_ < _" [fd, (W.int 0)]
  if b = true then do
    let t ← W.text fd
    raise (W.exc "ValueError" [(W.str (cs "Invalid file descriptor: " ++ t))])
  else do
    return fd
/-- stores the map of the selector at that time -/
def mapInit_w1 : O × O → M U O Unit := fun (self, selector) => do
  let x ← W.attr "_fd_to_key" selector
  W.setattr "_selector" self x
  return ()
/-- gives the length of the mapping of the selector, which is this one again -/
def mapLen_w1 : O → M U O O := fun self => do
  let z ← W.attr "_selector" self
  let d ← W.attr "_map" z
  let n ← W.num "len(_)" [d]
  return (W.int n)
/-- counts one less -/
def mapLen_w2 : O → M U O O := fun self => do
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let n ← W.num "len(_)" [d]
  return (W.int (n - 1))
/-- looks for the file object itself in the dict -/
def mapGet_w1 : O × O × Option O → M U O O := fun (self, fileobj, default') => do
  let default := default'.getD W.none
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  W.call "_.get(_, _)" [d, fileobj, default]
/-- forgets the default value -/
def mapGet_w2 : O × O × Option O → M U O O := fun (self, fileobj, default') => do
  let default := default'.getD W.none
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  W.call "_.get(_, _)" [d, fd, W.none]
/-- gives the default value for a file object that is not valid too -/
def mapGet_w3 : O × O × Option O → M U O O := fun (self, fileobj, default') => do
  let default := default'.getD W.none
  let z ← W.attr "_selector" self
  tryX (do
    let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
    let z ← W.attr "_selector" self
    let d ← W.attr "_fd_to_key" z
    W.call "_.get(_, _)" [d, fd, default]) (on W "ValueError" fun e => do
    return default)
/-- gives None for a file object that is not registered -/
def mapItem_w1 : O × O → M U O O := fun (self, fileobj) => do
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let x ← W.call "_.get(_)" [d, fd]
  return x
/-- names the number in place of the file object -/
def mapItem_w2 : O × O → M U O O := fun (self, fileobj) => do
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let x ← W.call "_.get(_)" [d, fd]
  if W.isNone x = true then do
    let t ← W.repr fd
    raise (W.exc "KeyError" [(W.str (t ++ cs " is not registered"))])
  else do
    return x
/-- raises a ValueError -/
def mapItem_w3 : O × O → M U O O := fun (self, fileobj) => do
  let z ← W.attr "_selector" self
  let fd ← W.call "_._fileobj_lookup(_)" [z, fileobj]
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let x ← W.call "_.get(_)" [d, fd]
  if W.isNone x = true then do
    let t ← W.repr fileobj
    raise (W.exc "ValueError" [(W.str (t ++ cs " is not registered"))])
  else do
    return x
/-- goes over the keys in place of the numbers -/
def mapIter_w1 : O → M U O O := fun self => do
  let z ← W.attr "_selector" self
  let d ← W.attr "_fd_to_key" z
  let v ← W.call "_.values()" [d]
  W.call "iter(_)" [v]
/-- goes over the mapping of the selector -/
def mapIter_w2 : O → M U O O := fun self => do
  let z ← W.attr "_selector" self
  let d ← W.attr "_map" z
  W.call "iter(_)" [d]
/-- gives None -/
def baseRegister_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  return W.none
/-- raises a RuntimeError -/
def baseUnregister_w1 : O × O → M U O O := fun (self, fileobj) => do
  raise (W.exc "RuntimeError" [])
/-- registers first -/
def baseModify_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let r ← W.call "_.register(_, _, _)" [self, fileobj, events, data]
  do_ W "_.unregister(_)" [self, fileobj]
  return r
/-- forgets the data -/
def baseModify_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  do_ W "_.unregister(_)" [self, fileobj]
  W.call "_.register(_, _, _)" [self, fileobj, events, W.none]
/-- gives the key from before -/
def baseModify_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let r ← W.call "_.unregister(_)" [self, fileobj]
  do_ W "_.register(_, _, _)" [self, fileobj, events, data]
  return r
/-- gives an empty list -/
def baseSelect_w1 : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  return (W.lst [])
/-- gives the selector -/
def baseClose_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- does not look whether the selector is closed -/
def baseGetKey_w1 : O × O → M U O O := fun (self, fileobj) => do
  let m ← W.call "_.get_map()" [self]
  if false = true then do
    fail W "RuntimeError" (cs "Selector is closed")
  else do
    tryX (do
      W.call "_[_]" [m, fileobj]) (on W "KeyError" fun e => do
      let t ← W.repr fileobj
      noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- asks for the truth of the map, so that an empty one counts as closed -/
def baseGetKey_w2 : O × O → M U O O := fun (self, fileobj) => do
  let m ← W.call "_.get_map()" [self]
  let b ← W.truth m
  if b = false then do
    fail W "RuntimeError" (cs "Selector is closed")
  else do
    tryX (do
      W.call "_[_]" [m, fileobj]) (on W "KeyError" fun e => do
      let t ← W.repr fileobj
      noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- hides a ValueError too -/
def baseGetKey_w3 : O × O → M U O O := fun (self, fileobj) => do
  let m ← W.call "_.get_map()" [self]
  if W.isNone m = true then do
    fail W "RuntimeError" (cs "Selector is closed")
  else do
    tryX (do
      W.call "_[_]" [m, fileobj]) (onAny W ["KeyError", "ValueError"] fun e => do
      let t ← W.repr fileobj
      noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- gives None, as if it were closed -/
def baseGetMap_w1 : O → M U O O := fun self => do
  return W.none
/-- gives None -/
def baseEnter_w1 : O → M U O O := fun self => do
  return W.none
/-- gives what `close` gives, so that a true value would hide an exception -/
def baseExit_w1 : O × O → M U O O := fun (self, args) => do
  W.call "_.close()" [self]
/-- does not close -/
def baseExit_w2 : O × O → M U O O := fun (self, args) => do
  return W.none
/-- makes the mapping of the dict -/
def implInit_w1 : O → M U O Unit := fun self => do
  let d ← W.call "{}" []
  W.setattr "_fd_to_key" self d
  let m ← W.call "_SelectorMapping(_)" [d]
  W.setattr "_map" self m
  return ()
/-- has no mapping -/
def implInit_w2 : O → M U O Unit := fun self => do
  let d ← W.call "{}" []
  W.setattr "_fd_to_key" self d
  let m ← W.call "_SelectorMapping(_)" [self]
  W.setattr "_map" self W.none
  return ()
/-- makes the mapping before the dict -/
def implInit_w3 : O → M U O Unit := fun self => do
  let m ← W.call "_SelectorMapping(_)" [self]
  W.setattr "_map" self m
  let d ← W.call "{}" []
  W.setattr "_fd_to_key" self d
  return ()
/-- does not look for a file object that has been closed -/
def implLookup_w1 (n : Nat) : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    W.call "_fileobj_to_fd(_)" [fileobj]) (on W "ValueError" fun e => do
    let r := (false, W.none)
    if r.1 = true then do
      return r.2
    else do
      raise e)
/-- looks also after another exception -/
def implLookup_w2 (n : Nat) : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    W.call "_fileobj_to_fd(_)" [fileobj]) (on W "Exception" fun e => do
    let r ← findKey W n self fileobj
    if r.1 = true then do
      return r.2
    else do
      raise e)
/-- its part `findKey` -/
def implLookup_w3_findKey (n : Nat) (self : O) (fileobj : O) : M U O (Bool × O) := do
  let d ← W.attr "_fd_to_key" self
  let v ← W.call "_.values()" [d]
  let r ← overE W n v () (fun u x => do
    let o ← W.attr "fileobj" x
    if W.same o fileobj = true then do
      let f ← W.attr "fd" x
      return .inr (true, x)
    else do
      return .inl ()) (fun _ => (false, W.none))
  return r
/-- gives the key in place of its number -/
def implLookup_w3 (n : Nat) : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    W.call "_fileobj_to_fd(_)" [fileobj]) (on W "ValueError" fun e => do
    let r ← implLookup_w3_findKey W n self fileobj
    if r.1 = true then do
      return r.2
    else do
      raise e)
/-- its part `badEvents` -/
def implRegister_w1_badEvents (events : O) : M U O Bool := do
  let b ← W.truth events
  if b = false then do
    return true
  else do
    let x ← W.call "_ & _" [events, (W.int (-8))]
    W.truth x
/-- takes an event 4 -/
def implRegister_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let b ← implRegister_w1_badEvents W events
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
/-- its part `badEvents` -/
def implRegister_w2_badEvents (events : O) : M U O Bool := do
  let b ← W.truth events
  if b = false then do
    return false
  else do
    let x ← W.call "_ & _" [events, (W.int (-4))]
    W.truth x
/-- takes no event for valid -/
def implRegister_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let b ← implRegister_w2_badEvents W events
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
/-- registers a number a second time -/
def implRegister_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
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
    if false = true then do
      let f ← W.attr "fd" x
      let t ← W.repr fileobj
      let u ← W.text f
      raise (W.exc "KeyError" [(W.str (t ++ cs " (FD " ++ u ++ cs ") is already registered"))])
    else do
      let d ← W.attr "_fd_to_key" self
      let f ← W.attr "fd" x
      do_ W "_[_] = _" [d, f, x]
      return x
/-- stores the key only in the result -/
def implRegister_w4 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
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
      return x
/-- leaves the key in the dict -/
def implUnregister_w1 : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    let d ← W.attr "_fd_to_key" self
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    W.call "_[_]" [d, fd]) (on W "KeyError" fun e => do
    let t ← W.repr fileobj
    noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- hides a ValueError of the lookup too -/
def implUnregister_w2 : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    let d ← W.attr "_fd_to_key" self
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    W.call "_.pop(_)" [d, fd]) (on W "Exception" fun e => do
    let t ← W.repr fileobj
    noCause W (W.exc "KeyError" [W.str (t ++ cs " is not registered")]))
/-- gives None if it is not registered -/
def implUnregister_w3 : O × O → M U O O := fun (self, fileobj) => do
  tryX (do
    let d ← W.attr "_fd_to_key" self
    let fd ← W.call "_._fileobj_lookup(_)" [self, fileobj]
    W.call "_.pop(_)" [d, fd]) (on W "KeyError" fun e => do
    return W.none)
/-- registers new events without the data -/
def implModify_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← keyOf W self fileobj
  let v ← W.attr "events" x
  let b ← W.test "_ != _" [events, v]
  if b = true then do
    do_ W "_.unregister(_)" [self, fileobj]
    W.call "_.register(_, _, _)" [self, fileobj, events, W.none]
  else do
    let v ← W.attr "data" x
    let b ← W.test "_ != _" [data, v]
    if b = false then do
      return x
    else do
      let y ← W.call "_._replace(data=_)" [x, data]
      storeKey W self y
/-- does not store the key with the new data -/
def implModify_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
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
      return y
/-- gives the old key after a change of the data -/
def implModify_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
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
      let _ ← storeKey W self y
      return x
/-- takes it for the first registration without `unregister` -/
def implModify_w4 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← keyOf W self fileobj
  let v ← W.attr "events" x
  let b ← W.test "_ != _" [events, v]
  if b = true then do
    W.call "_.register(_, _, _)" [self, fileobj, events, data]
  else do
    let v ← W.attr "data" x
    let b ← W.test "_ != _" [data, v]
    if b = false then do
      return x
    else do
      let y ← W.call "_._replace(data=_)" [x, data]
      storeKey W self y
/-- keeps the map -/
def implClose_w1 : O → M U O Unit := fun self => do
  let d ← W.attr "_fd_to_key" self
  do_ W "_.clear()" [d]
  return ()
/-- keeps the keys -/
def implClose_w2 : O → M U O Unit := fun self => do
  let d ← W.attr "_fd_to_key" self
  W.setattr "_map" self W.none
  return ()
/-- sets the dict to None -/
def implClose_w3 : O → M U O Unit := fun self => do
  let d ← W.attr "_fd_to_key" self
  W.setattr "_fd_to_key" self W.none
  W.setattr "_map" self W.none
  return ()
/-- gives the dict itself, which one could change -/
def implGetMap_w1 : O → M U O O := fun self => do
  W.attr "_fd_to_key" self
/-- makes a new mapping each time, also after `close` -/
def implGetMap_w2 : O → M U O O := fun self => do
  W.call "_SelectorMapping(_)" [self]
/-- gives None -/
def implGetMap_w3 : O → M U O O := fun self => do
  let x ← W.attr "_map" self
  return W.none
/-- has one set for both -/
def selInit_w1 : O → M U O Unit := fun self => do
  do_ W "super().__init__()" [self]
  let a ← W.call "set()" []
  W.setattr "_readers" self a
  W.setattr "_writers" self a
  return ()
/-- does not call the base class -/
def selInit_w2 : O → M U O Unit := fun self => do
  let a ← W.call "set()" []
  W.setattr "_readers" self a
  let b ← W.call "set()" []
  W.setattr "_writers" self b
  return ()
/-- exchanges the two sets -/
def selRegister_w1 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  addFor W self x events (W.int 1) ("_writers")
  addFor W self x events (W.int 2) ("_readers")
  return x
/-- watches for reading only -/
def selRegister_w2 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, data]
  addFor W self x events (W.int 1) ("_readers")
  return x
/-- forgets the data -/
def selRegister_w3 : O × O × O × Option O → M U O O := fun (self, fileobj, events, data') => do
  let data := data'.getD W.none
  let x ← W.call "super().register(_, _, _)" [self, fileobj, events, W.none]
  addFor W self x events (W.int 1) ("_readers")
  addFor W self x events (W.int 2) ("_writers")
  return x
/-- goes on waiting until one can write -/
def selUnregister_w1 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  let l ← W.attr "_readers" self
  let f ← W.attr "fd" x
  do_ W "_.discard(_)" [l, f]
  return x
/-- removes it, which is a KeyError if it is not there -/
def selUnregister_w2 : O × O → M U O O := fun (self, fileobj) => do
  let x ← W.call "super().unregister(_)" [self, fileobj]
  let l ← W.attr "_readers" self
  let f ← W.attr "fd" x
  do_ W "_.remove(_)" [l, f]
  let l ← W.attr "_writers" self
  let f ← W.attr "fd" x
  do_ W "_.remove(_)" [l, f]
  return x
/-- its part `addReady` -/
def selSelect_w1_addReady (ready : List O) (x : O) (events : O) : M U O (List O) := do
  let m := events
  return (ready ++ [W.tup [x, m]])
/-- gives the events that it was not asked for too -/
def selSelect_w1 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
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
        selSelect_w1_addReady W l x e
    return (W.lst l)
/-- exchanges reading and writing -/
def selSelect_w2 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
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
        let i ← andInt W b 2
        let b ← W.test "_ in _" [fd, w]
        let o ← andInt W b 1
        let e ← W.call "_ | _" [i, o]
        addReady W l x e
    return (W.lst l)
/-- lets an InterruptedError go on -/
def selSelect_w3 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← atLeast0 W timeout
  let r ← (tryX (do
    let a ← W.attr "_readers" self
    let b ← W.attr "_writers" self
    let l ← W.call "_._select(_, _, _, _)" [self, a, b, (W.lst []), t]
    let p ← W.triple l
    return (true, p)) (on W "KeyError" fun e => do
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
/-- its part `atLeast0` -/
def selSelect_w4_atLeast0 (timeout : O) : M U O O := do
  if W.isNone timeout = true then do
    return W.none
  else do
    return timeout
/-- passes a negative timeout on -/
def selSelect_w4 (n : Nat) : O × Option O → M U O O := fun (self, timeout') => do
  let timeout := timeout'.getD W.none
  let t ← selSelect_w4_atLeast0 W timeout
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
