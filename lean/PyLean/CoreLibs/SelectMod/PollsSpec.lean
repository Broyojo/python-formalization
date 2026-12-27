import PyLean.CoreLibs.SelectMod.Polls
import PyLean.CoreLibs.SelectMod.MapsSpec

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

/-- `__init__` of the base class, and then `_selector` is what `_selector_cls()` gives. -/
def PollInitIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "super().__init__()" [self]; after c := W.call "_._selector_cls()" [self]; put "_selector" self c; gives ()
theorem pollInit_only : Only (fun a s R => PollInitIs W a s (Ret R) (Err R)) (pollInit W) := by same_p pollInit PollInitIs []
/-- `v and self.<name>`: the value itself if it is false, else the attribute -/
def AndAttrIs (h : O → U → Prop) (v : O) (self : O) (name : String) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth v; if b = true then
    Go h (W.attr name self) s k
  else
  gives v
theorem andAttr_is {h : O → U → Prop} {v : O} {self : O} {name : String} {s : U} {k : O → U → Prop} : Tries (andAttr W v self name s) k h ↔ AndAttrIs W h v self name s k := by
  part_p andAttr AndAttrIs []
/-- `(events & 1 and self._EVENT_READ) | (events & 2 and self._EVENT_WRITE)`: for a bit that is there, the number of the lower selector for it -/
def MaskOfIs (h : O → U → Prop) (events : O) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  after a := W.call "_ & _" [events, (W.int 1)]; AndAttrIs W h a self ("_EVENT_READ") s fun a s =>
  after b := W.call "_ & _" [events, (W.int 2)]; AndAttrIs W h b self ("_EVENT_WRITE") s fun b s =>
  Go h (W.call "_ | _" [a, b]) s k
theorem maskOf_is {h : O → U → Prop} {events : O} {self : O} {s : U} {k : O → U → Prop} : Tries (maskOf W events self s) k h ↔ MaskOfIs W h events self s k := by
  part_p maskOf MaskOfIs [andAttr_is]
/-- `unregister` of the base class, and then the exception goes on. -/
def UndoIs (h : O → U → Prop) (self : O) (fileobj : O) (e : O) (s : U) (k : Unit → U → Prop) : Prop :=
  then! W.call "super().unregister(_)" [self, fileobj]; h e s
theorem undo_is {h : O → U → Prop} {self : O} {fileobj : O} {e : O} {s : U} {k : Unit → U → Prop} : Tries (undo W self fileobj e s) k h ↔ UndoIs W h self fileobj e s k := by
  part_p undo UndoIs []
/-- `register` of the base class, whose key is the result. Then the lower selector registers `key.fd` with its own number for each of the bits 1 and 2 that is in the events. After any exception of this call, or of the two reads for it, the file object is taken out again by `unregister` of the base class, and the exception goes on; an exception of the numbers for the events goes on without that. -/
def PollRegisterIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  after x := W.call "super().register(_, _, _)" [self, fileobj, events, data]; MaskOfIs W h events self s fun m s =>
  let h := fun (e : O) (s : U) => (
    UndoIs W h self fileobj e s fun _ s =>
    gives x : Prop)
  after l := W.attr "_selector" self; after f := W.attr "fd" x; then! W.call "_.register(_, _)" [l, f, m]; gives x
theorem pollRegister_only : Only (fun a s R => PollRegisterIs W a s (Ret R) (Err R)) (pollRegister W) := by same_p pollRegister PollRegisterIs [maskOf_is, undo_is]
/-- `unregister` of the base class, whose key is the result; then the lower selector unregisters `key.fd`, where an OSError is ignored. -/
def PollUnregisterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  after x := W.call "super().unregister(_)" [self, fileobj]; let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives x
    else h e s : Prop)
  after l := W.attr "_selector" self; after f := W.attr "fd" x; then! W.call "_.unregister(_)" [l, f]; gives x
theorem pollUnregister_only : Only (fun a s R => PollUnregisterIs W a s (Ret R) (Err R)) (pollUnregister W) := by same_p pollUnregister PollUnregisterIs []
/-- The item of `_fd_to_key` for the number of `_fileobj_lookup(fileobj)`; a KeyError of these steps becomes the KeyError `<repr of the file object> is not registered` without a cause. -/
def PollKeyIs (h : O → U → Prop) (self : O) (fileobj : O) (s : U) (k : O → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "KeyError" e = true then
      after t := W.repr fileobj; NoCauseIs W h (W.exc "KeyError" [W.str (t ++ cs " is not registered")]) s k
    else h e s : Prop)
  after d := W.attr "_fd_to_key" self; after fd := W.call "_._fileobj_lookup(_)" [self, fileobj]; Go h (W.call "_[_]" [d, fd]) s k
theorem pollKey_is {h : O → U → Prop} {self : O} {fileobj : O} {s : U} {k : O → U → Prop} : Tries (pollKey W self fileobj s) k h ↔ PollKeyIs W h self fileobj s k := by
  part_p pollKey PollKeyIs [noCause_is]
/-- `modify(key.fd, <the numbers for the events>)` of the lower selector; after any exception of it, `unregister` of the base class, and the exception goes on. -/
def PollChangeIs (h : O → U → Prop) (self : O) (fileobj : O) (events : O) (x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  MaskOfIs W h events self s fun m s =>
  let h := fun (e : O) (s : U) => (
    UndoIs W h self fileobj e s k : Prop)
  after l := W.attr "_selector" self; after f := W.attr "fd" x; then! W.call "_.modify(_, _)" [l, f, m]; gives ()
theorem pollChange_is {h : O → U → Prop} {self : O} {fileobj : O} {events : O} {x : O} {s : U} {k : Unit → U → Prop} : Tries (pollChange W self fileobj events x s) k h ↔ PollChangeIs W h self fileobj events x s k := by
  part_p pollChange PollChangeIs [maskOf_is, undo_is]
/-- The key of the file object, where a KeyError becomes the KeyError `<repr of the file object> is not registered` without a cause. If the events are not equal to those of the key, the lower selector modifies `key.fd` to its numbers for the bits 1 and 2 of the events; after any exception of it the file object is taken out by `unregister` of the base class, and the exception goes on. The events are not checked: a value without one of the two bits is passed on as 0 and stored. After that the data are compared with those of the key. If one of the two is not equal, the key with both new values, from `_replace`, is stored and is the result, else the old key is. -/
def PollModifyIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  PollKeyIs W h self fileobj s fun x s =>
  after v := W.attr "events" x; after b := W.test "_ != _" [events, v]; let k := fun u (s : U) => (
    after v := W.attr "data" x; after c := W.test "_ != _" [data, v]; let g := (b || c)
    if g = false then
      gives x
    else
    after y := W.call "_._replace(events=_, data=_)" [x, events, data]; after d := W.attr "_fd_to_key" self; after f := W.attr "fd" y; then! W.call "_[_] = _" [d, f, y]; gives y : Prop)
  if b = false then
    gives ()
  else
  PollChangeIs W h self fileobj events x s k
theorem pollModify_only : Only (fun a s R => PollModifyIs W a s (Ret R) (Err R)) (pollModify W) := by same_p pollModify PollModifyIs [pollKey_is, pollChange_is]
/-- None if it is None; 0 if it is at most 0; else `math.ceil(timeout * 1e3)`, the milliseconds, rounded up -/
def PollTimeIs (h : O → U → Prop) (timeout : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone timeout = true then
    gives W.none
  else
  after b := W.test "_ <= _" [timeout, (W.int 0)]; if b = true then
    gives (W.int 0)
  else
  after v := W.call "_ * _" [timeout, (W.glob "1000.0")]; Go h (W.call "math.ceil(_)" [v]) s k
theorem pollTime_is {h : O → U → Prop} {timeout : O} {s : U} {k : O → U → Prop} : Tries (pollTime W timeout s) k h ↔ PollTimeIs W h timeout s k := by
  part_p pollTime PollTimeIs []
/-- `event & ~self.<name> and n` -/
def OffBitIs (h : O → U → Prop) (event : O) (self : O) (name : String) (n : Int) (s : U) (k : O → U → Prop) : Prop :=
  after a := W.attr name self; after a := W.call "~_" [a]; after v := W.call "_ & _" [event, a]; after b := W.truth v; if b = true then
    gives (W.int n)
  else
  gives v
theorem offBit_is {h : O → U → Prop} {event : O} {self : O} {name : String} {n : Int} {s : U} {k : O → U → Prop} : Tries (offBit W event self name n s) k h ↔ OffBitIs W h event self name n s k := by
  part_p offBit OffBitIs []
/-- The key with those of the events that are in `key.events`, at the end of the list: 2 is there if the event has a bit that is not in `_EVENT_READ`, and 1 if it has one that is not in `_EVENT_WRITE`. -/
def PollAddIs (h : O → U → Prop) (self : O) (ready : List O) (x : O) (event : O) (s : U) (k : (List O) → U → Prop) : Prop :=
  OffBitIs W h event self ("_EVENT_READ") 2 s fun a s =>
  OffBitIs W h event self ("_EVENT_WRITE") 1 s fun b s =>
  after e := W.call "_ | _" [a, b]; AddReadyIs W h ready x e s k
theorem pollAdd_is {h : O → U → Prop} {self : O} {ready : List O} {x : O} {event : O} {s : U} {k : (List O) → U → Prop} : Tries (pollAdd W self ready x event s) k h ↔ PollAddIs W h self ready x event s k := by
  part_p pollAdd PollAddIs [offBit_is, addReady_is]
/-- `poll` of the lower selector with None if the timeout is None, with 0 if it is at most 0, else with `math.ceil(timeout * 1e3)`; an InterruptedError of it gives an empty list. For each item of what it gives, unpacked into the number and the event: if `_fd_to_key.get`, looked up once, gives a true key, the list gets the pair of the key and those of the events that are in `key.events`, where 2 is there if the event has a bit that is not in `_EVENT_READ`, and 1 if it has one that is not in `_EVENT_WRITE`; so an error or a hang-up counts as both. -/
def PollSelectIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2.getD W.none
  PollTimeIs W h timeout s fun t s =>
  let k := fun r (s : U) => (
    if r.1 = false then
      gives (W.lst [])
    else
    after d := W.attr "_fd_to_key" self; after g := W.attr "get" d; Over W h n r.2 ([] : List O) (fun l i s k =>
      after p := W.pair i; after x := W.call "_(_)" [g, p.1]; after b := W.truth x; if b = false then
        gives l
      else
      PollAddIs W h self l x p.2 s k) s fun l s =>
    gives (W.lst l) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "InterruptedError" e = true then
      gives (false, W.none)
    else h e s : Prop)
  after l := W.attr "_selector" self; after p := W.call "_.poll(_)" [l, t]; gives (true, p)
theorem pollSelect_only (n : Nat) : Only (fun a s R => PollSelectIs W n a s (Ret R) (Err R)) (pollSelect W n) := by same_p pollSelect PollSelectIs [pollTime_is, pollAdd_is]
/-- `fileno()` of `_selector` -/
def EpollFilenoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after l := W.attr "_selector" self; Go h (W.call "_.fileno()" [l]) s k
theorem epollFileno_only : Only (fun a s R => EpollFilenoIs W a s (Ret R) (Err R)) (epollFileno W) := by same_p epollFileno EpollFilenoIs []
/-- -1 if it is None; 0 if it is at most 0; else `math.ceil(timeout * 1e3) * 1e-3`, the seconds, rounded up to a millisecond -/
def EpollTimeIs (h : O → U → Prop) (timeout : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone timeout = true then
    gives (W.int (-1))
  else
  after b := W.test "_ <= _" [timeout, (W.int 0)]; if b = true then
    gives (W.int 0)
  else
  after v := W.call "_ * _" [timeout, (W.glob "1000.0")]; after v := W.call "math.ceil(_)" [v]; Go h (W.call "_ * _" [v, (W.glob "0.001")]) s k
theorem epollTime_is {h : O → U → Prop} {timeout : O} {s : U} {k : O → U → Prop} : Tries (epollTime W timeout s) k h ↔ EpollTimeIs W h timeout s k := by
  part_p epollTime EpollTimeIs []
/-- `event & <name> and n` -/
def OffGlobIs (h : O → U → Prop) (event : O) (name : String) (n : Int) (s : U) (k : O → U → Prop) : Prop :=
  after v := W.call "_ & _" [event, (W.glob name)]; after b := W.truth v; if b = true then
    gives (W.int n)
  else
  gives v
theorem offGlob_is {h : O → U → Prop} {event : O} {name : String} {n : Int} {s : U} {k : O → U → Prop} : Tries (offGlob W event name n s) k h ↔ OffGlobIs W h event name n s k := by
  part_p offGlob OffGlobIs []
/-- The key with those of the events that are in `key.events`, at the end of the list: 2 is there if the event has a bit that is not EPOLLIN, and 1 if it has one that is not EPOLLOUT. -/
def EpollAddIs (h : O → U → Prop) (ready : List O) (x : O) (event : O) (s : U) (k : (List O) → U → Prop) : Prop :=
  OffGlobIs W h event ("_NOT_EPOLLIN") 2 s fun a s =>
  OffGlobIs W h event ("_NOT_EPOLLOUT") 1 s fun b s =>
  after e := W.call "_ | _" [a, b]; AddReadyIs W h ready x e s k
theorem epollAdd_is {h : O → U → Prop} {ready : List O} {x : O} {event : O} {s : U} {k : (List O) → U → Prop} : Tries (epollAdd W ready x event s) k h ↔ EpollAddIs W h ready x event s k := by
  part_p epollAdd EpollAddIs [offGlob_is, addReady_is]
/-- `poll` of the lower selector with two arguments: -1 if the timeout is None, 0 if it is at most 0, else `math.ceil(timeout * 1e3) * 1e-3`; and the number of keys, or 1 if that is 0. An InterruptedError of it gives an empty list. For each item of what it gives, unpacked into the number and the event: if `_fd_to_key.get`, looked up each time, gives a true key, the list gets the pair of the key and those of the events that are in `key.events`, where 2 is there if the event has a bit of `_NOT_EPOLLIN`, and 1 if it has one of `_NOT_EPOLLOUT`. -/
def EpollSelectIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2.getD W.none
  EpollTimeIs W h timeout s fun t s =>
  after d := W.attr "_fd_to_key" self; after m := W.num "len(_)" [d]; let m := if m = 0 then (1 : Int) else m
  let k := fun r (s : U) => (
    if r.1 = false then
      gives (W.lst [])
    else
    after d := W.attr "_fd_to_key" self; Over W h n r.2 ([] : List O) (fun l i s k =>
      after p := W.pair i; after x := W.call "_.get(_)" [d, p.1]; after b := W.truth x; if b = false then
        gives l
      else
      EpollAddIs W h l x p.2 s k) s fun l s =>
    gives (W.lst l) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "InterruptedError" e = true then
      gives (false, W.none)
    else h e s : Prop)
  after l := W.attr "_selector" self; after p := W.call "_.poll(_, _)" [l, t, (W.int m)]; gives (true, p)
theorem epollSelect_only (n : Nat) : Only (fun a s R => EpollSelectIs W n a s (Ret R) (Err R)) (epollSelect W n) := by same_p epollSelect EpollSelectIs [epollTime_is, epollAdd_is]
/-- `close()` of `_selector`, and then `close` of the base class. After an exception of the first the second is not called. -/
def CloseBothIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after l := W.attr "_selector" self; then! W.call "_.close()" [l]; then! W.call "super().close()" [self]; gives ()
theorem closeBoth_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (closeBoth W self s) k h ↔ CloseBothIs W h self s k := by
  part_p closeBoth CloseBothIs []
/-- `close()` of `_selector`, and then `close` of the base class. After an exception of the first the second is not called. -/
def EpollCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  CloseBothIs W h self s k
theorem epollClose_only : Only (fun a s R => EpollCloseIs W a s (Ret R) (Err R)) (epollClose W) := by same_p epollClose EpollCloseIs [closeBoth_is]
/-- `fileno()` of `_selector` -/
def DevpollFilenoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after l := W.attr "_selector" self; Go h (W.call "_.fileno()" [l]) s k
theorem devpollFileno_only : Only (fun a s R => DevpollFilenoIs W a s (Ret R) (Err R)) (devpollFileno W) := by same_p devpollFileno DevpollFilenoIs []
/-- `close()` of `_selector`, and then `close` of the base class. After an exception of the first the second is not called. -/
def DevpollCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  CloseBothIs W h self s k
theorem devpollClose_only : Only (fun a s R => DevpollCloseIs W a s (Ret R) (Err R)) (devpollClose W) := by same_p devpollClose DevpollCloseIs [closeBoth_is]
/-- `__init__` of the base class; then `_selector` is a new `select.kqueue()` and `_max_events` is 0. -/
def QueueInitIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "super().__init__()" [self]; after q := W.call "select.kqueue()" []; put "_selector" self q; put "_max_events" self (W.int 0); gives ()
theorem queueInit_only : Only (fun a s R => QueueInitIs W a s (Ret R) (Err R)) (queueInit W) := by same_p queueInit QueueInitIs []
/-- `fileno()` of `_selector` -/
def QueueFilenoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after l := W.attr "_selector" self; Go h (W.call "_.fileno()" [l]) s k
theorem queueFileno_only : Only (fun a s R => QueueFilenoIs W a s (Ret R) (Err R)) (queueFileno W) := by same_p queueFileno QueueFilenoIs []
/-- If the bit is in the events: a `kevent` of `key.fd`, the filter and KQ_EV_ADD, `control` of the queue with the list of it, 0 and 0, and then `_max_events` grows by 1. -/
def AddEventIs (h : O → U → Prop) (self : O) (x : O) (events : O) (bit : Int) (filter : String) (s : U) (k : Unit → U → Prop) : Prop :=
  after v := W.call "_ & _" [events, (W.int bit)]; after b := W.truth v; if b = false then
    gives ()
  else
  after f := W.attr "fd" x; after q := W.call "select.kevent(_, _, _)" [f, (W.glob filter), (W.glob "select.KQ_EV_ADD")]; after l := W.attr "_selector" self;
  then! W.call "_.control(_, _, _)" [l, (W.lst [q]), (W.int 0), (W.int 0)]; after m := W.attr "_max_events" self; after m := W.call "_ += _" [m, (W.int 1)]; put "_max_events" self m; gives ()
theorem addEvent_is {h : O → U → Prop} {self : O} {x : O} {events : O} {bit : Int} {filter : String} {s : U} {k : Unit → U → Prop} : Tries (addEvent W self x events bit filter s) k h ↔ AddEventIs W h self x events bit filter s k := by
  part_p addEvent AddEventIs []
/-- `register` of the base class, whose key is the result. Then for bit 1 and KQ_FILTER_READ, and after it for bit 2 and KQ_FILTER_WRITE, if the bit is in the events: a `kevent` of `key.fd`, the filter and KQ_EV_ADD, `control` of the queue with the list of it, 0 and 0, and `_max_events` grows by 1. After any exception of these steps the file object is taken out by `unregister` of the base class, and the exception goes on; the read filter that was added before an error of the write filter stays in the queue, and in `_max_events`. -/
def QueueRegisterIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2.1; let events := a.2.2.1; let data := a.2.2.2.getD W.none
  after x := W.call "super().register(_, _, _)" [self, fileobj, events, data]; let h := fun (e : O) (s : U) => (
    UndoIs W h self fileobj e s fun _ s =>
    gives x : Prop)
  AddEventIs W h self x events 1 ("select.KQ_FILTER_READ") s fun _ s =>
  AddEventIs W h self x events 2 ("select.KQ_FILTER_WRITE") s fun _ s =>
  gives x
theorem queueRegister_only : Only (fun a s R => QueueRegisterIs W a s (Ret R) (Err R)) (queueRegister W) := by same_p queueRegister QueueRegisterIs [addEvent_is, undo_is]
/-- If the bit is in `key.events`: a `kevent` of `key.fd`, the filter and KQ_EV_DELETE; `_max_events` gets less by 1; `control` of the queue with the list of it, 0 and 0, where an OSError is ignored. -/
def DelEventIs (h : O → U → Prop) (self : O) (x : O) (bit : Int) (filter : String) (s : U) (k : Unit → U → Prop) : Prop :=
  after v := W.attr "events" x; after v := W.call "_ & _" [v, (W.int bit)]; after b := W.truth v; if b = false then
    gives ()
  else
  after f := W.attr "fd" x; after q := W.call "select.kevent(_, _, _)" [f, (W.glob filter), (W.glob "select.KQ_EV_DELETE")]; after m := W.attr "_max_events" self;
  after m := W.call "_ -= _" [m, (W.int 1)]; put "_max_events" self m; let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives ()
    else h e s : Prop)
  after l := W.attr "_selector" self; then! W.call "_.control(_, _, _)" [l, (W.lst [q]), (W.int 0), (W.int 0)]; gives ()
theorem delEvent_is {h : O → U → Prop} {self : O} {x : O} {bit : Int} {filter : String} {s : U} {k : Unit → U → Prop} : Tries (delEvent W self x bit filter s) k h ↔ DelEventIs W h self x bit filter s k := by
  part_p delEvent DelEventIs []
/-- `unregister` of the base class, whose key is the result. Then for bit 1 and KQ_FILTER_READ, and after it for bit 2 and KQ_FILTER_WRITE, if the bit is in `key.events`: a `kevent` of `key.fd`, the filter and KQ_EV_DELETE, `_max_events` gets less by 1, and `control` of the queue with the list of it, 0 and 0, where an OSError is ignored. -/
def QueueUnregisterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let fileobj := a.2
  after x := W.call "super().unregister(_)" [self, fileobj]; DelEventIs W h self x 1 ("select.KQ_FILTER_READ") s fun _ s =>
  DelEventIs W h self x 2 ("select.KQ_FILTER_WRITE") s fun _ s =>
  gives x
theorem queueUnregister_only : Only (fun a s R => QueueUnregisterIs W a s (Ret R) (Err R)) (queueUnregister W) := by same_p queueUnregister QueueUnregisterIs [delEvent_is]
/-- `flag == <filter> and n` -/
def FlagIntIs (h : O → U → Prop) (flag : O) (filter : String) (n : Int) (s : U) (k : O → U → Prop) : Prop :=
  after v := W.call "_ == _" [flag, (W.glob filter)]; after b := W.truth v; if b = true then
    gives (W.int n)
  else
  gives v
theorem flagInt_is {h : O → U → Prop} {flag : O} {filter : String} {n : Int} {s : U} {k : O → U → Prop} : Tries (flagInt W flag filter n s) k h ↔ FlagIntIs W h flag filter n s k := by
  part_p flagInt FlagIntIs []
/-- None if it is None, else `max(timeout, 0)` -/
def MaxTimeIs (h : O → U → Prop) (timeout : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone timeout = true then
    gives W.none
  else
  Go h (W.call "max(_, _)" [timeout, (W.int 0)]) s k
theorem maxTime_is {h : O → U → Prop} {timeout : O} {s : U} {k : O → U → Prop} : Tries (maxTime W timeout s) k h ↔ MaxTimeIs W h timeout s k := by
  part_p maxTime MaxTimeIs []
/-- `control(None, <max>, <timeout>)` of the queue, where the first number is `_max_events`, or 1 if that is false, and the timeout is None or else `max(timeout, 0)`; an InterruptedError of it gives an empty list. For each item of what it gives: if `_fd_to_key.get`, looked up once, gives a true key for its `ident`, the list gets the pair of the key and those of the events that are in `key.events`, where 1 is there if its `filter`, read before the key is looked up, is equal to KQ_FILTER_READ, and 2 if it is equal to KQ_FILTER_WRITE. -/
def QueueSelectIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let timeout := a.2.getD W.none
  MaxTimeIs W h timeout s fun t s =>
  after m := W.attr "_max_events" self; after b := W.truth m; let m := if b = true then m else W.int 1
  let k := fun r (s : U) => (
    if r.1 = false then
      gives (W.lst [])
    else
    after d := W.attr "_fd_to_key" self; after g := W.attr "get" d; Over W h n r.2 ([] : List O) (fun l i s k =>
      after f := W.attr "ident" i; after v := W.attr "filter" i; after x := W.call "_(_)" [g, f]; after b := W.truth x; if b = false then
        gives l
      else
      FlagIntIs W h v ("select.KQ_FILTER_READ") 1 s fun a s =>
      FlagIntIs W h v ("select.KQ_FILTER_WRITE") 2 s fun b s =>
      after e := W.call "_ | _" [a, b]; AddReadyIs W h l x e s k) s fun l s =>
    gives (W.lst l) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "InterruptedError" e = true then
      gives (false, W.none)
    else h e s : Prop)
  after l := W.attr "_selector" self; after p := W.call "_.control(_, _, _)" [l, W.none, m, t]; gives (true, p)
theorem queueSelect_only (n : Nat) : Only (fun a s R => QueueSelectIs W n a s (Ret R) (Err R)) (queueSelect W n) := by same_p queueSelect QueueSelectIs [maxTime_is, flagInt_is, addReady_is]
/-- `close()` of `_selector`, and then `close` of the base class. After an exception of the first the second is not called. -/
def QueueCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  CloseBothIs W h self s k
theorem queueClose_only : Only (fun a s R => QueueCloseIs W a s (Ret R) (Err R)) (queueClose W) := by same_p queueClose QueueCloseIs [closeBoth_is]
/-- False if `select` has no attribute of this name, or None there. Else it is called. If the name is equal to `poll`, `poll(0)` of the new object is called, else `close()`; the result is True. An OSError of one of these steps gives False. -/
def CanUseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let method := a
  after c := W.call "getattr(_, _, _)" [(W.glob "select"), method, W.none]; if W.isNone c = true then
    gives (W.bool false)
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives (W.bool false)
    else h e s : Prop)
  after o := W.call "_()" [c]; after b := W.test "_ == _" [method, (W.s "poll")]; if b = true then
    then! W.call "_.poll(_)" [o, (W.int 0)]; gives (W.bool true)
  else
  then! W.call "_.close()" [o]; gives (W.bool true)
theorem canUse_only : Only (fun a s R => CanUseIs W a s (Ret R) (Err R)) (canUse W) := by same_p canUse CanUseIs []
/-- `KqueueSelector` if `_can_use('kqueue')` is true, else `EpollSelector` if `_can_use('epoll')` is, else `DevpollSelector` if `_can_use('devpoll')` is, else `PollSelector` if `_can_use('poll')` is, else `SelectSelector`; none is asked for after the first that is true. -/
def ChooseDefaultIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.call "_can_use(_)" [(W.s "kqueue")]; after b := W.truth b; if b = true then
    gives (W.glob "KqueueSelector")
  else
  after b := W.call "_can_use(_)" [(W.s "epoll")]; after b := W.truth b; if b = true then
    gives (W.glob "EpollSelector")
  else
  after b := W.call "_can_use(_)" [(W.s "devpoll")]; after b := W.truth b; if b = true then
    gives (W.glob "DevpollSelector")
  else
  after b := W.call "_can_use(_)" [(W.s "poll")]; after b := W.truth b; if b = true then
    gives (W.glob "PollSelector")
  else
  gives (W.glob "SelectSelector")
theorem chooseDefault_only : Only (fun a s R => ChooseDefaultIs W a s (Ret R) (Err R)) (chooseDefault W) := by same_p chooseDefault ChooseDefaultIs []
end
end PyLean.CoreLibs.SelectMod
