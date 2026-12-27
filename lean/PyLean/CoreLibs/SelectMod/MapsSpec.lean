import PyLean.CoreLibs.SelectMod.Maps

/-! What these functions of Lib/selectors.py return, raise, change and call, for every outside -/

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
def NoCauseIs (h : O → U → Prop) (e : O) (s : U) (k : O → U → Prop) : Prop :=
  put "__cause__" e W.none; h e s
theorem noCause_is {h : O → U → Prop} {e : O} {s : U} {k : O → U → Prop} : Tries (noCause W e s) k h ↔ NoCauseIs W h e s k := by
  part_p noCause NoCauseIs []
/-- An int is its own number; for another object it is `int(fileobj.fileno())`, where an AttributeError, TypeError or ValueError of one of the two calls becomes the ValueError `Invalid file object: <repr>` without a cause. A number less than 0 is the ValueError `Invalid file descriptor: <number>`. -/
def FileobjToFdIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fileobj := a
  after b := W.test "isinstance(_, int)" [fileobj]; let k := fun fd (s : U) => (
    after b := W.test "_ < _" [fd, (W.int 0)]; if b = true then
      after t := W.text fd; h (W.exc "ValueError" [(W.str (cs "Invalid file descriptor: " ++ t))]) s
    else
    gives fd : Prop)
  if b = true then
    gives fileobj
  else
  let h := fun (e : O) (s : U) => (
    if ["AttributeError", "TypeError", "ValueError"].any (W.isExc · e) = true then
      after t := W.repr fileobj; NoCauseIs W h (W.exc "ValueError" [W.str (cs "Invalid file object: " ++ t)]) s k
    else h e s : Prop)
  after x := W.call "_.fileno()" [fileobj]; Go h (W.call "int(_)" [x]) s k
theorem fileobjToFd_only : Only (fun a s R => FileobjToFdIs W a s (Ret R) (Err R)) (fileobjToFd W) := by same_p fileobjToFd FileobjToFdIs [noCause_is]
/-- `_selector` is the selector. -/
def MapInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let selector := a.2
  let _ := W
  put "_selector" self selector; gives ()
theorem mapInit_only : Only (fun a s R => MapInitIs W a s (Ret R) (Err R)) (mapInit W) := by same_p mapInit MapInitIs []
/-- The length of the dict `_selector._fd_to_key` -/
def MapLenIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after z := W.attr "_selector" self; after d := W.attr "_fd_to_key" z; after n := W.num "len(_)" [d]; gives (W.int n)
theorem mapLen_only : Only (fun a s R => MapLenIs W a s (Ret R) (Err R)) (mapLen W) := by same_p mapLen MapLenIs []
/-- `_selector._fileobj_lookup(fileobj)`, and then `get` of the dict of the keys with that number and the default value, None if left out. An exception of the lookup, as the ValueError for a file object that is not valid, goes on: the default value is not given for it. -/
def MapGetIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let default := a.2.2.getD W.none
  after z := W.attr "_selector" self; after fd := W.call "_._fileobj_lookup(_)" [z, fileobj]; after z := W.attr "_selector" self; after d := W.attr "_fd_to_key" z;
  Go h (W.call "_.get(_, _)" [d, fd, default]) s k
theorem mapGet_only : Only (fun a s R => MapGetIs W a s (Ret R) (Err R)) (mapGet W) := by same_p mapGet MapGetIs []
/-- `_selector._fileobj_lookup(fileobj)`, and then `get` of the dict of the keys with that number; if that gives None, a KeyError `<repr of the file object> is not registered`. -/
def MapItemIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  after z := W.attr "_selector" self; after fd := W.call "_._fileobj_lookup(_)" [z, fileobj]; after z := W.attr "_selector" self; after d := W.attr "_fd_to_key" z;
  after x := W.call "_.get(_)" [d, fd]; if W.isNone x = true then
    after t := W.repr fileobj; h (W.exc "KeyError" [(W.str (t ++ cs " is not registered"))]) s
  else
  gives x
theorem mapItem_only : Only (fun a s R => MapItemIs W a s (Ret R) (Err R)) (mapItem W) := by same_p mapItem MapItemIs []
/-- `iter` of the dict `_selector._fd_to_key`, so the numbers -/
def MapIterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after z := W.attr "_selector" self; after d := W.attr "_fd_to_key" z; Go h (W.call "iter(_)" [d]) s k
theorem mapIter_only : Only (fun a s R => MapIterIs W a s (Ret R) (Err R)) (mapIter W) := by same_p mapIter MapIterIs []
/-- NotImplementedError without arguments, whatever the arguments are; no step is made. The body is constant. -/
def BaseRegisterIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  h (W.exc "NotImplementedError" []) s
theorem baseRegister_only : Only (fun a s R => BaseRegisterIs W a s (Ret R) (Err R)) (baseRegister W) := by same_p baseRegister BaseRegisterIs []
/-- NotImplementedError without arguments, whatever the arguments are; no step is made. The body is constant. -/
def BaseUnregisterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  h (W.exc "NotImplementedError" []) s
theorem baseUnregister_only : Only (fun a s R => BaseUnregisterIs W a s (Ret R) (Err R)) (baseUnregister W) := by same_p baseUnregister BaseUnregisterIs []
/-- `unregister(fileobj)`, and then what `register(fileobj, events, data)` gives; the data are None if left out. After an exception of `unregister` nothing is registered. -/
def BaseModifyIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  then! W.call "_.unregister(_)" [self, fileobj]; Go h (W.call "_.register(_, _, _)" [self, fileobj, events, data]) s k
theorem baseModify_only : Only (fun a s R => BaseModifyIs W a s (Ret R) (Err R)) (baseModify W) := by same_p baseModify BaseModifyIs []
/-- NotImplementedError without arguments, whatever the arguments are; no step is made. The body is constant. -/
def BaseSelectIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2.getD W.none
  h (W.exc "NotImplementedError" []) s
theorem baseSelect_only : Only (fun a s R => BaseSelectIs W a s (Ret R) (Err R)) (baseSelect W) := by same_p baseSelect BaseSelectIs []
/-- None; no step is made. The body is constant. -/
def BaseCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem baseClose_only : Only (fun a s R => BaseCloseIs W a s (Ret R) (Err R)) (baseClose W) := by same_p baseClose BaseCloseIs []
/-- `get_map()`; if that is None, the RuntimeError `Selector is closed`. Else the item of the map for the file object, where a KeyError becomes the KeyError `<repr of the file object> is not registered` without a cause. -/
def BaseGetKeyIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  after m := W.call "_.get_map()" [self]; if W.isNone m = true then
    raises "RuntimeError" (cs "Selector is closed")
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "KeyError" e = true then
      after t := W.repr fileobj; NoCauseIs W h (W.exc "KeyError" [W.str (t ++ cs " is not registered")]) s k
    else h e s : Prop)
  Go h (W.call "_[_]" [m, fileobj]) s k
theorem baseGetKey_only : Only (fun a s R => BaseGetKeyIs W a s (Ret R) (Err R)) (baseGetKey W) := by same_p baseGetKey BaseGetKeyIs [noCause_is]
/-- NotImplementedError without arguments, whatever the arguments are; no step is made. The body is constant. -/
def BaseGetMapIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  h (W.exc "NotImplementedError" []) s
theorem baseGetMap_only : Only (fun a s R => BaseGetMapIs W a s (Ret R) (Err R)) (baseGetMap W) := by same_p baseGetMap BaseGetMapIs []
/-- The selector itself; no step is made. The body is constant. -/
def BaseEnterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let _ := W
  gives self
theorem baseEnter_only : Only (fun a s R => BaseEnterIs W a s (Ret R) (Err R)) (baseEnter W) := by same_p baseEnter BaseEnterIs []
/-- `close()`, whatever the arguments are; the result is None, so an exception of the block goes on. -/
def BaseExitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let args := a.2
  then! W.call "_.close()" [self]; gives W.none
theorem baseExit_only : Only (fun a s R => BaseExitIs W a s (Ret R) (Err R)) (baseExit W) := by same_p baseExit BaseExitIs []
/-- `_fd_to_key` is a new dict, and then `_map` a `_SelectorMapping` of the selector. -/
def ImplInitIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after d := W.call "{}" []; put "_fd_to_key" self d; after m := W.call "_SelectorMapping(_)" [self]; put "_map" self m; gives ()
theorem implInit_only : Only (fun a s R => ImplInitIs W a s (Ret R) (Err R)) (implInit W) := by same_p implInit ImplInitIs []
/-- Is there a key whose `fileobj` is the file object itself, and the `fd` of the first one -/
def FindKeyIs (n : Nat) (h : O → U → Prop) (self : O) (fileobj : O) (s : U) (k : (Bool × O) → U → Prop) : Prop :=
  after d := W.attr "_fd_to_key" self; after v := W.call "_.values()" [d]; OverE W h n v () (fun u x s k =>
    after o := W.attr "fileobj" x; if W.same o fileobj = true then
      after f := W.attr "fd" x; gives (.inr (true, f))
    else
    gives (.inl ())) (fun _ => (false, W.none)) s fun r s =>
  gives r
theorem findKey_is {n : Nat} {h : O → U → Prop} {self : O} {fileobj : O} {s : U} {k : (Bool × O) → U → Prop} : Tries (findKey W n self fileobj s) k h ↔ FindKeyIs W n h self fileobj s k := by
  part_p findKey FindKeyIs []
/-- `_fileobj_to_fd(fileobj)`. After a ValueError, the values of `_fd_to_key` are gone through, in order: the first whose `fileobj` is the file object itself gives its `fd`; if there is none the ValueError goes on. -/
def ImplLookupIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  let h := fun (e : O) (s : U) => (
    if W.isExc "ValueError" e = true then
      FindKeyIs W n h self fileobj s fun r s =>
      if r.1 = true then
        gives r.2
      else
      h e s
    else h e s : Prop)
  Go h (W.call "_fileobj_to_fd(_)" [fileobj]) s k
theorem implLookup_only (n : Nat) : Only (fun a s R => ImplLookupIs W n a s (Ret R) (Err R)) (implLookup W n) := by same_p implLookup ImplLookupIs [findKey_is]
/-- Are the events false, or is there another bit than 1 and 2 in them? -/
def BadEventsIs (h : O → U → Prop) (events : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after b := W.truth events; if b = false then
    gives true
  else
  after x := W.call "_ & _" [events, (W.int (-4))]; Go h (W.truth x) s k
theorem badEvents_is {h : O → U → Prop} {events : O} {s : U} {k : Bool → U → Prop} : Tries (badEvents W events s) k h ↔ BadEventsIs W h events s k := by
  part_p badEvents BadEventsIs []
/-- If the events are false or have another bit than 1 and 2, a ValueError `Invalid events: <repr>`, before anything is asked of the file object. Else a new SelectorKey of the file object, the number that `_fileobj_lookup` gives, the events and the data, which are None if left out. If its `fd` is in `_fd_to_key`, a KeyError `<repr of the file object> (FD <fd>) is already registered`; else the key is stored there and is the result. -/
def ImplRegisterIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  BadEventsIs W h events s fun b s =>
  if b = true then
    after t := W.repr events; h (W.exc "ValueError" [(W.str (cs "Invalid events: " ++ t))]) s
  else
  after fd := W.call "_._fileobj_lookup(_)" [self, fileobj]; after x := W.call "SelectorKey(_, _, _, _)" [fileobj, fd, events, data]; after f := W.attr "fd" x;
  after d := W.attr "_fd_to_key" self; after b := W.test "_ in _" [f, d]; if b = true then
    after f := W.attr "fd" x; after t := W.repr fileobj; after u := W.text f; h (W.exc "KeyError" [(W.str (t ++ cs " (FD " ++ u ++ cs ") is already registered"))]) s
  else
  after d := W.attr "_fd_to_key" self; after f := W.attr "fd" x; then! W.call "_[_] = _" [d, f, x]; gives x
theorem implRegister_only : Only (fun a s R => ImplRegisterIs W a s (Ret R) (Err R)) (implRegister W) := by same_p implRegister ImplRegisterIs [badEvents_is]
/-- The key that `_fd_to_key.pop` gives for the number of `_fileobj_lookup(fileobj)`. A KeyError of these steps becomes the KeyError `<repr of the file object> is not registered` without a cause; a ValueError of the lookup goes on. -/
def ImplUnregisterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  let h := fun (e : O) (s : U) => (
    if W.isExc "KeyError" e = true then
      after t := W.repr fileobj; NoCauseIs W h (W.exc "KeyError" [W.str (t ++ cs " is not registered")]) s k
    else h e s : Prop)
  after d := W.attr "_fd_to_key" self; after fd := W.call "_._fileobj_lookup(_)" [self, fileobj]; Go h (W.call "_.pop(_)" [d, fd]) s k
theorem implUnregister_only : Only (fun a s R => ImplUnregisterIs W a s (Ret R) (Err R)) (implUnregister W) := by same_p implUnregister ImplUnregisterIs [noCause_is]
/-- The item of `_fd_to_key` for the number of `_fileobj_lookup(fileobj)`; a KeyError of these steps becomes the KeyError `<repr of the file object> is not registered` without a cause. -/
def KeyOfIs (h : O → U → Prop) (self : O) (fileobj : O) (s : U) (k : O → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "KeyError" e = true then
      after t := W.repr fileobj; NoCauseIs W h (W.exc "KeyError" [W.str (t ++ cs " is not registered")]) s k
    else h e s : Prop)
  after d := W.attr "_fd_to_key" self; after fd := W.call "_._fileobj_lookup(_)" [self, fileobj]; Go h (W.call "_[_]" [d, fd]) s k
theorem keyOf_is {h : O → U → Prop} {self : O} {fileobj : O} {s : U} {k : O → U → Prop} : Tries (keyOf W self fileobj s) k h ↔ KeyOfIs W h self fileobj s k := by
  part_p keyOf KeyOfIs [noCause_is]
/-- `_fd_to_key[key.fd] = key`; the result is the key. -/
def StoreKeyIs (h : O → U → Prop) (self : O) (x : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.attr "_fd_to_key" self; after f := W.attr "fd" x; then! W.call "_[_] = _" [d, f, x]; gives x
theorem storeKey_is {h : O → U → Prop} {self : O} {x : O} {s : U} {k : O → U → Prop} : Tries (storeKey W self x s) k h ↔ StoreKeyIs W h self x s k := by
  part_p storeKey StoreKeyIs []
/-- The key of the file object as in `unregister`, but it stays. If the events are not equal to those of the key, `unregister(fileobj)` and then `register(fileobj, events, data)`, whose value is the result: if that raises, as for events that are not valid, the file object is not registered any more. Else, if the data are not equal to those of the key, the key with these data, from `_replace`, is stored and is the result. Else the key, and nothing changes. -/
def ImplModifyIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  KeyOfIs W h self fileobj s fun x s =>
  after v := W.attr "events" x; after b := W.test "_ != _" [events, v]; if b = true then
    then! W.call "_.unregister(_)" [self, fileobj]; Go h (W.call "_.register(_, _, _)" [self, fileobj, events, data]) s k
  else
  after v := W.attr "data" x; after b := W.test "_ != _" [data, v]; if b = false then
    gives x
  else
  after y := W.call "_._replace(data=_)" [x, data]; StoreKeyIs W h self y s k
theorem implModify_only : Only (fun a s R => ImplModifyIs W a s (Ret R) (Err R)) (implModify W) := by same_p implModify ImplModifyIs [keyOf_is, storeKey_is]
/-- `_fd_to_key` is cleared, and `_map` becomes None. -/
def ImplCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after d := W.attr "_fd_to_key" self; then! W.call "_.clear()" [d]; put "_map" self W.none; gives ()
theorem implClose_only : Only (fun a s R => ImplCloseIs W a s (Ret R) (Err R)) (implClose W) := by same_p implClose ImplCloseIs []
/-- `_map` -/
def ImplGetMapIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  Go h (W.attr "_map" self) s k
theorem implGetMap_only : Only (fun a s R => ImplGetMapIs W a s (Ret R) (Err R)) (implGetMap W) := by same_p implGetMap ImplGetMapIs []
/-- `__init__` of the base class, and then `_readers` and `_writers`, each a new set. -/
def SelInitIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "super().__init__()" [self]; after a := W.call "set()" []; put "_readers" self a; after b := W.call "set()" []; put "_writers" self b; gives ()
theorem selInit_only : Only (fun a s R => SelInitIs W a s (Ret R) (Err R)) (selInit W) := by same_p selInit SelInitIs []
/-- If the bit is in the events, `key.fd` is added to the set. -/
def AddForIs (h : O → U → Prop) (self : O) (x : O) (events : O) (bit : O) (name : String) (s : U) (k : Unit → U → Prop) : Prop :=
  after v := W.call "_ & _" [events, bit]; after b := W.truth v; if b = false then
    gives ()
  else
  after l := W.attr name self; after f := W.attr "fd" x; then! W.call "_.add(_)" [l, f]; gives ()
theorem addFor_is {h : O → U → Prop} {self : O} {x : O} {events : O} {bit : O} {name : String} {s : U} {k : Unit → U → Prop} : Tries (addFor W self x events bit name s) k h ↔ AddForIs W h self x events bit name s k := by
  part_p addFor AddForIs []
/-- `register` of the base class, whose key is the result. Its `fd` is added to `_readers` if bit 1 is in the events, and to `_writers` if bit 2 is. -/
def SelRegisterIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  after x := W.call "super().register(_, _, _)" [self, fileobj, events, data]; AddForIs W h self x events (W.int 1) ("_readers") s fun _ s =>
  AddForIs W h self x events (W.int 2) ("_writers") s fun _ s =>
  gives x
theorem selRegister_only : Only (fun a s R => SelRegisterIs W a s (Ret R) (Err R)) (selRegister W) := by same_p selRegister SelRegisterIs [addFor_is]
/-- `unregister` of the base class, whose key is the result. Its `fd` is discarded from `_readers` and then from `_writers`. -/
def SelUnregisterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  after x := W.call "super().unregister(_)" [self, fileobj]; after l := W.attr "_readers" self; after f := W.attr "fd" x; then! W.call "_.discard(_)" [l, f]; after l := W.attr "_writers" self;
  after f := W.attr "fd" x; then! W.call "_.discard(_)" [l, f]; gives x
theorem selUnregister_only : Only (fun a s R => SelUnregisterIs W a s (Ret R) (Err R)) (selUnregister W) := by same_p selUnregister SelUnregisterIs []
/-- None if it is None, else `max(timeout, 0)` -/
def AtLeast0Is (h : O → U → Prop) (timeout : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone timeout = true then
    gives W.none
  else
  Go h (W.call "max(_, _)" [timeout, (W.int 0)]) s k
theorem atLeast0_is {h : O → U → Prop} {timeout : O} {s : U} {k : O → U → Prop} : Tries (atLeast0 W timeout s) k h ↔ AtLeast0Is W h timeout s k := by
  part_p atLeast0 AtLeast0Is []
/-- `b and n`: False, or the number -/
def AndIntIs (h : O → U → Prop) (b : Bool) (n : Int) (s : U) (k : O → U → Prop) : Prop :=
  if b = true then
    gives (W.int n)
  else
  gives (W.bool false)
theorem andInt_is {h : O → U → Prop} {b : Bool} {n : Int} {s : U} {k : O → U → Prop} : Tries (andInt W b n s) k h ↔ AndIntIs W h b n s k := by
  part_p andInt AndIntIs []
/-- The key with those of the events that are in `key.events`, at the end of the list -/
def AddReadyIs (h : O → U → Prop) (ready : List O) (x : O) (events : O) (s : U) (k : (List O) → U → Prop) : Prop :=
  after v := W.attr "events" x; after m := W.call "_ & _" [events, v]; gives (ready ++ [W.tup [x, m]])
theorem addReady_is {h : O → U → Prop} {ready : List O} {x : O} {events : O} {s : U} {k : (List O) → U → Prop} : Tries (addReady W ready x events s) k h ↔ AddReadyIs W h ready x events s k := by
  part_p addReady AddReadyIs []
/-- `_select` with `_readers`, `_writers`, an empty list and the timeout, which is None or else `max(timeout, 0)`; an InterruptedError of it gives an empty list. What it gives is unpacked into three. For each member of the union of the first two, as sets: if `_fd_to_key.get`, looked up once, gives a true key, the list gets the pair of the key and those of the events that are in `key.events`, where 1 is there if the number is in the first, and 2 if it is in the second. (On a platform other than Windows `_select` is `select.select`.) -/
def SelSelectIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2.getD W.none
  AtLeast0Is W h timeout s fun t s =>
  let k := fun r (s : U) => (
    if r.1 = false then
      gives (W.lst [])
    else
    let p := r.2
    after r := W.call "frozenset(_)" [p.1]; after w := W.call "frozenset(_)" [p.2.1]; after u := W.call "_ | _" [r, w]; after d := W.attr "_fd_to_key" self; after g := W.attr "get" d;
    Over W h n u ([] : List O) (fun l fd s k =>
      after x := W.call "_(_)" [g, fd]; after b := W.truth x; if b = false then
        gives l
      else
      after b := W.test "_ in _" [fd, r]; AndIntIs W h b 1 s fun i s =>
      after b := W.test "_ in _" [fd, w]; AndIntIs W h b 2 s fun o s =>
      after e := W.call "_ | _" [i, o]; AddReadyIs W h l x e s k) s fun l s =>
    gives (W.lst l) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "InterruptedError" e = true then
      gives (false, (W.none, W.none, W.none))
    else h e s : Prop)
  after a := W.attr "_readers" self; after b := W.attr "_writers" self; after l := W.call "_._select(_, _, _, _)" [self, a, b, (W.lst []), t]; after p := W.triple l; gives (true, p)
theorem selSelect_only (n : Nat) : Only (fun a s R => SelSelectIs W n a s (Ret R) (Err R)) (selSelect W n) := by same_p selSelect SelSelectIs [atLeast0_is, andInt_is, addReady_is]
end
end PyLean.CoreLibs.SelectMod
