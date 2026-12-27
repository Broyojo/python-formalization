import PyLean.CoreLibs.ThreadMod.Sync

/-! Lib/threading.py: `Semaphore`, `BoundedSemaphore`, `Event` and `Barrier`: what each function returns, raises, changes and calls, for every outside -/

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

/-- `Semaphore.__init__`: `value < 0`, 1 if it is left out: ValueError(`semaphore initial value must be >= 0`), and nothing is set. Else `_cond` is a new `Condition(Lock())` and `_value` the value. -/
def SemaphoreInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let value := a.2.getD (W.int 1)
  after b := W.test "_ < _" [value, (W.int 0)];
  if b = true then
    h (W.exc "ValueError" [(W.s "semaphore initial value must be >= 0")]) s
  else
    after Lock := W.call "Lock()" [];
    after Condition := W.call "Condition(_)" [Lock];
    put "_cond" self Condition;
    put "_value" self value;
    gives W.none
theorem semaphoreInit_only : Only (fun a s R => SemaphoreInitIs W a s (Ret R) (Err R)) (semaphoreInit W) := by same_p semaphoreInit SemaphoreInitIs []
/-- `Semaphore.__repr__`: The text `<M.Q at H: value=V>` with module, qualname, the id in hexadecimal and `_value`. -/
def SemaphoreReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cls := W.attr "__class__" self;
  after module := W.attr "__module__" cls;
  after txt := W.text module;
  after qualname := W.attr "__qualname__" cls;
  after txt2 := W.text qualname;
  after id := W.call "id(_)" [self];
  after format := W.call "format(_, '#x')" [id];
  after txt3 := W.text format;
  after value := W.attr "_value" self;
  after txt4 := W.text value;
  gives (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs ">"))
theorem semaphoreRepr_only : Only (fun a s R => SemaphoreReprIs W a s (Ret R) (Err R)) (semaphoreRepr W) := by same_p semaphoreRepr SemaphoreReprIs []
/-- `Semaphore.acquire`: With a false `blocking` and a timeout that is not None: ValueError(`can't specify timeout for non-blocking acquire`), and the condition is not touched. Else, with `_cond` held: as long as `_value == 0`, a false `blocking` ends in False; without a timeout, `_cond.wait(None)`; with one, the end is `_time()` plus it, computed before the first `wait(timeout)`, and later the rest is computed anew and one `<= 0` ends in False. Is `_value` not 0, it becomes one less and True is given. What `wait` gives is not looked at. -/
def SemaphoreAcquireIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let blocking := a.2.1.getD (W.bool true)
  let timeout := a.2.2.getD W.none
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      h (W.exc "ValueError" [(W.s "can't specify timeout for non-blocking acquire")]) s
    else
      after cond := W.attr "_cond" self;
      let k := fun (rc : O) (s : U) => (
        gives rc : Prop)
      WithE W h cond s k fun _ s k h =>
      While W h (fun (st : O × O) s k =>
        after value := W.attr "_value" self;
        after b3 := W.test "_ == _" [value, (W.int 0)];
        if b3 = true then
          after b4 := W.truth blocking;
          if b4 = false then
            gives (.inr ((st.1, st.2), false))
          else
            if W.isNone st.1 = false then
              if W.isNone st.2 = true then
                after time := W.call "_time()" [];
                after endtime := W.call "_ + _" [time, st.1];
                after cond2 := W.attr "_cond" self;
                then! W.call "_.wait(_)" [cond2, st.1];
                gives (.inl (st.1, endtime))
              else
                after time2 := W.call "_time()" [];
                after timeout2 := W.call "_ - _" [st.2, time2];
                after b5 := W.test "_ <= _" [timeout2, (W.int 0)];
                if b5 = true then
                  gives (.inr ((timeout2, st.2), false))
                else
                  after cond3 := W.attr "_cond" self;
                  then! W.call "_.wait(_)" [cond3, timeout2];
                  gives (.inl (timeout2, st.2))
            else
              after cond4 := W.attr "_cond" self;
              then! W.call "_.wait(_)" [cond4, st.1];
              gives (.inl (st.1, st.2))
        else
          gives (.inr ((st.1, st.2), true))) n (timeout, W.none) s fun r2 s =>
      if r2.2 = true then
        after value2 := W.attr "_value" self;
        after val := W.call "_ -= _" [value2, (W.int 1)];
        put "_value" self val;
        gives (W.bool true)
      else
        gives (W.bool false) : Prop)
  after b2 := W.truth blocking;
  if b2 = false then
    gives (!W.isNone timeout)
  else
    gives false
theorem semaphoreAcquire_only (n : Nat) : Only (fun a s R => SemaphoreAcquireIs W n a s (Ret R) (Err R)) (semaphoreAcquire W n) := by same_p semaphoreAcquire SemaphoreAcquireIs []
/-- `Semaphore.release`: `n < 1`, 1 if it is left out: ValueError(`n must be one or more`). Else, with `_cond` held, `_value` grows by n and then `_cond.notify(n)` is called. -/
def SemaphoreReleaseIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let num := a.2.getD (W.int 1)
  after b := W.test "_ < _" [num, (W.int 1)];
  if b = true then
    h (W.exc "ValueError" [(W.s "n must be one or more")]) s
  else
    after cond := W.attr "_cond" self;
    WithE W h cond s k fun _ s k h =>
    after value := W.attr "_value" self;
    after val := W.call "_ += _" [value, num];
    put "_value" self val;
    after cond2 := W.attr "_cond" self;
    then! W.call "_.notify(_)" [cond2, num];
    gives W.none
theorem semaphoreRelease_only : Only (fun a s R => SemaphoreReleaseIs W a s (Ret R) (Err R)) (semaphoreRelease W) := by same_p semaphoreRelease SemaphoreReleaseIs []
/-- `Semaphore.__exit__`: `self.release()`, whatever the arguments are; None is given. -/
def SemaphoreExitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let typ := a.2.1
  let v := a.2.2.1
  let tb := a.2.2.2
  then! W.call "_.release()" [self];
  gives W.none
theorem semaphoreExit_only : Only (fun a s R => SemaphoreExitIs W a s (Ret R) (Err R)) (semaphoreExit W) := by same_p semaphoreExit SemaphoreExitIs []
/-- `BoundedSemaphore.__init__`: `Semaphore.__init__` with the value, 1 if it is left out, and after it `_initial_value` is the value. -/
def BoundedSemaphoreInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let value := a.2.getD (W.int 1)
  then! W.call "super().__init__(_)" [self, value];
  put "_initial_value" self value;
  gives W.none
theorem boundedSemaphoreInit_only : Only (fun a s R => BoundedSemaphoreInitIs W a s (Ret R) (Err R)) (boundedSemaphoreInit W) := by same_p boundedSemaphoreInit BoundedSemaphoreInitIs []
/-- `BoundedSemaphore.__repr__`: The text `<M.Q at H: value=V/I>` with module, qualname, the id in hexadecimal, `_value` and `_initial_value`. -/
def BoundedSemaphoreReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cls := W.attr "__class__" self;
  after module := W.attr "__module__" cls;
  after txt := W.text module;
  after qualname := W.attr "__qualname__" cls;
  after txt2 := W.text qualname;
  after id := W.call "id(_)" [self];
  after format := W.call "format(_, '#x')" [id];
  after txt3 := W.text format;
  after value := W.attr "_value" self;
  after txt4 := W.text value;
  after initial_value := W.attr "_initial_value" self;
  after txt5 := W.text initial_value;
  gives (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": value=" ++ txt4 ++ cs "/" ++ txt5 ++ cs ">"))
theorem boundedSemaphoreRepr_only : Only (fun a s R => BoundedSemaphoreReprIs W a s (Ret R) (Err R)) (boundedSemaphoreRepr W) := by same_p boundedSemaphoreRepr BoundedSemaphoreReprIs []
/-- `BoundedSemaphore.release`: `n < 1`, 1 if it is left out: ValueError(`n must be one or more`). Else, with `_cond` held: `_value + n > _initial_value` is a ValueError(`Semaphore released too many times`) and nothing changes; else `_value` grows by n and `_cond.notify(n)` is called. -/
def BoundedSemaphoreReleaseIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let num := a.2.getD (W.int 1)
  after b := W.test "_ < _" [num, (W.int 1)];
  if b = true then
    h (W.exc "ValueError" [(W.s "n must be one or more")]) s
  else
    after cond := W.attr "_cond" self;
    WithE W h cond s k fun _ s k h =>
    after value := W.attr "_value" self;
    after val := W.call "_ + _" [value, num];
    after initial_value := W.attr "_initial_value" self;
    after b2 := W.test "_ > _" [val, initial_value];
    if b2 = true then
      h (W.exc "ValueError" [(W.s "Semaphore released too many times")]) s
    else
      after value2 := W.attr "_value" self;
      after val2 := W.call "_ += _" [value2, num];
      put "_value" self val2;
      after cond2 := W.attr "_cond" self;
      then! W.call "_.notify(_)" [cond2, num];
      gives W.none
theorem boundedSemaphoreRelease_only : Only (fun a s R => BoundedSemaphoreReleaseIs W a s (Ret R) (Err R)) (boundedSemaphoreRelease W) := by same_p boundedSemaphoreRelease BoundedSemaphoreReleaseIs []
/-- `Event.__init__`: `_cond` is a new `Condition(Lock())` and `_flag` False. -/
def EventInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after Lock := W.call "Lock()" [];
  after Condition := W.call "Condition(_)" [Lock];
  put "_cond" self Condition;
  put "_flag" self (W.bool false);
  gives W.none
theorem eventInit_only : Only (fun a s R => EventInitIs W a s (Ret R) (Err R)) (eventInit W) := by same_p eventInit EventInitIs []
/-- `Event.__repr__`: The text `<M.Q at H: S>`, where S is `set` if `_flag` is true, else `unset`. -/
def EventReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cls := W.attr "__class__" self;
  after flag := W.attr "_flag" self;
  after b := W.truth flag;
  let k := fun (status : O) (s : U) => (
    after module := W.attr "__module__" cls;
    after txt := W.text module;
    after qualname := W.attr "__qualname__" cls;
    after txt2 := W.text qualname;
    after id := W.call "id(_)" [self];
    after format := W.call "format(_, '#x')" [id];
    after txt3 := W.text format;
    after txt4 := W.text status;
    gives (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": " ++ txt4 ++ cs ">")) : Prop)
  if b = true then
    gives (W.s "set")
  else
    gives (W.s "unset")
theorem eventRepr_only : Only (fun a s R => EventReprIs W a s (Ret R) (Err R)) (eventRepr W) := by same_p eventRepr EventReprIs []
/-- `Event._at_fork_reinit`: `_cond._at_fork_reinit()`; the flag is kept. -/
def EventAtForkReinitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cond := W.attr "_cond" self;
  then! W.call "_._at_fork_reinit()" [cond];
  gives W.none
theorem eventAtForkReinit_only : Only (fun a s R => EventAtForkReinitIs W a s (Ret R) (Err R)) (eventAtForkReinit W) := by same_p eventAtForkReinit EventAtForkReinitIs []
/-- `Event.is_set`: Gives `_flag`; the condition is not touched. -/
def EventIsSetIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after flag := W.attr "_flag" self;
  gives flag
theorem eventIsSet_only : Only (fun a s R => EventIsSetIs W a s (Ret R) (Err R)) (eventIsSet W) := by same_p eventIsSet EventIsSetIs []
/-- `Event.isSet`: Warns with DeprecationWarning, `isSet() is deprecated, use is_set() instead` and stacklevel 2, and then what `self.is_set()` gives is given; if the warning is raised, nothing more is done. -/
def EventIsSetOldIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isSet() is deprecated, use is_set() instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  after is_set := W.call "_.is_set()" [self];
  gives is_set
theorem eventIsSetOld_only : Only (fun a s R => EventIsSetOldIs W a s (Ret R) (Err R)) (eventIsSetOld W) := by same_p eventIsSetOld EventIsSetOldIs []
/-- `Event.set`: With `_cond` held, `_flag` is True and then `_cond.notify_all()` is called. -/
def EventSetIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cond := W.attr "_cond" self;
  WithE W h cond s k fun _ s k h =>
  put "_flag" self (W.bool true);
  after cond2 := W.attr "_cond" self;
  then! W.call "_.notify_all()" [cond2];
  gives W.none
theorem eventSet_only : Only (fun a s R => EventSetIs W a s (Ret R) (Err R)) (eventSet W) := by same_p eventSet EventSetIs []
/-- `Event.clear`: With `_cond` held, `_flag` is False; nobody is woken. -/
def EventClearIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cond := W.attr "_cond" self;
  WithE W h cond s k fun _ s k h =>
  put "_flag" self (W.bool false);
  gives W.none
theorem eventClear_only : Only (fun a s R => EventClearIs W a s (Ret R) (Err R)) (eventClear W) := by same_p eventClear EventClearIs []
/-- `Event.wait`: With `_cond` held: `_flag` as it is if it is true, else what `_cond.wait(timeout)` gives, with the timeout passed on and None if it is left out. -/
def EventWaitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  after cond := W.attr "_cond" self;
  WithE W h cond s k fun _ s k h =>
  after signaled := W.attr "_flag" self;
  after b := W.truth signaled;
  let k := fun (signaled2 : O) (s : U) => (
    gives signaled2 : Prop)
  if b = false then
    after cond2 := W.attr "_cond" self;
    after signaled3 := W.call "_.wait(_)" [cond2, timeout];
    gives signaled3
  else
    gives signaled
theorem eventWait_only : Only (fun a s R => EventWaitIs W a s (Ret R) (Err R)) (eventWait W) := by same_p eventWait EventWaitIs []
/-- `Barrier.__init__`: `parties < 1`: ValueError(`parties must be >= 1`), and nothing is set. Else `_cond` is a new `Condition(Lock())`, then `_action`, `_timeout` and `_parties` are the arguments, None for the first two if they are left out, and `_state` and `_count` 0. -/
def BarrierInitIs (a : O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let parties := a.2.1
  let action := a.2.2.1.getD W.none
  let timeout := a.2.2.2.getD W.none
  after b := W.test "_ < _" [parties, (W.int 1)];
  if b = true then
    h (W.exc "ValueError" [(W.s "parties must be >= 1")]) s
  else
    after Lock := W.call "Lock()" [];
    after Condition := W.call "Condition(_)" [Lock];
    put "_cond" self Condition;
    put "_action" self action;
    put "_timeout" self timeout;
    put "_parties" self parties;
    put "_state" self (W.int 0);
    put "_count" self (W.int 0);
    gives W.none
theorem barrierInit_only : Only (fun a s R => BarrierInitIs W a s (Ret R) (Err R)) (barrierInit W) := by same_p barrierInit BarrierInitIs []
/-- `Barrier.__repr__`: The text `<M.Q at H: broken>` if `self.broken` is true, else `<M.Q at H: waiters=N/P>` with `n_waiting` and `parties`. -/
def BarrierReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cls := W.attr "__class__" self;
  after broken := W.attr "broken" self;
  after b := W.truth broken;
  if b = true then
    after module := W.attr "__module__" cls;
    after txt := W.text module;
    after qualname := W.attr "__qualname__" cls;
    after txt2 := W.text qualname;
    after id := W.call "id(_)" [self];
    after format := W.call "format(_, '#x')" [id];
    after txt3 := W.text format;
    gives (W.str (cs "<" ++ txt ++ cs "." ++ txt2 ++ cs " at " ++ txt3 ++ cs ": broken>"))
  else
    after module2 := W.attr "__module__" cls;
    after txt4 := W.text module2;
    after qualname2 := W.attr "__qualname__" cls;
    after txt5 := W.text qualname2;
    after id2 := W.call "id(_)" [self];
    after format2 := W.call "format(_, '#x')" [id2];
    after txt6 := W.text format2;
    after n_waiting := W.attr "n_waiting" self;
    after txt7 := W.text n_waiting;
    after parties := W.attr "parties" self;
    after txt8 := W.text parties;
    gives (W.str (cs "<" ++ txt4 ++ cs "." ++ txt5 ++ cs " at " ++ txt6 ++ cs ": waiters=" ++ txt7 ++ cs "/" ++ txt8 ++ cs ">"))
theorem barrierRepr_only : Only (fun a s R => BarrierReprIs W a s (Ret R) (Err R)) (barrierRepr W) := by same_p barrierRepr BarrierReprIs []
/-- `Barrier.wait`: The timeout is `self._timeout` if it is None or left out. With `_cond` held: `self._enter()`, whose exception goes out with nothing changed; the index is the old `_count`, which grows by one; if index + 1 is `_parties`, `self._release()`, else `self._wait(timeout)`; the index is given. In each outcome after the count grew, it is made one less and `self._exit()` is called. -/
def BarrierWaitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  let k := fun (timeout2 : O) (s : U) => (
    after cond := W.attr "_cond" self;
    WithE W h cond s k fun _ s k h =>
    then! W.call "_._enter()" [self];
    after index := W.attr "_count" self;
    after count := W.attr "_count" self;
    after val := W.call "_ += _" [count, (W.int 1)];
    put "_count" self val;
    let k0 := k
    let h0 := h
    let k := fun (v0 : O) (s : U) => (
      after count2 := W.attr "_count" self;
      after val3 := W.call "_ -= _" [count2, (W.int 1)];
      put "_count" self val3;
      then! W.call "_._exit()" [self];
      k0 v0 s : Prop)
    let h := fun (e0 : O) (s : U) => (
      after count2 := W.attr "_count" self;
      after val3 := W.call "_ -= _" [count2, (W.int 1)];
      put "_count" self val3;
      then! W.call "_._exit()" [self];
      h0 e0 s : Prop)
    after val2 := W.call "_ + _" [index, (W.int 1)];
    after parties := W.attr "_parties" self;
    after b := W.test "_ == _" [val2, parties];
    let k := fun (u : Unit) (s : U) => (
      gives index : Prop)
    if b = true then
      then! W.call "_._release()" [self];
      gives ()
    else
      then! W.call "_._wait(_)" [self, timeout2];
      gives () : Prop)
  if W.isNone timeout = true then
    after timeout4 := W.attr "_timeout" self;
    gives timeout4
  else
    gives timeout
theorem barrierWait_only : Only (fun a s R => BarrierWaitIs W a s (Ret R) (Err R)) (barrierWait W) := by same_p barrierWait BarrierWaitIs []
/-- `Barrier._enter`: As long as `_state` is -1 or 1, `_cond.wait()` without a timeout. Then a state below 0 is a BrokenBarrierError without arguments, and one that is not 0 an AssertionError. -/
def BarrierEnterIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  While W h (fun (u : Unit) s k =>
    after state := W.attr "_state" self;
    let k := fun (b : Bool) (s : U) => (
      if b = true then
        after cond := W.attr "_cond" self;
        then! W.call "_.wait()" [cond];
        gives (.inl ())
      else
        gives (.inr ()) : Prop)
    after b2 := W.test "_ == _" [state, (W.int (-1))];
    if b2 = true then
      gives true
    else
      after b3 := W.test "_ == _" [state, (W.int 1)];
      gives b3) n () s fun u2 s =>
  after state2 := W.attr "_state" self;
  after b4 := W.test "_ < _" [state2, (W.int 0)];
  if b4 = true then
    h (W.exc "BrokenBarrierError" []) s
  else
    after state3 := W.attr "_state" self;
    after b5 := W.test "_ == _" [state3, (W.int 0)];
    if b5 = false then
      h (W.exc "AssertionError" []) s
    else
      gives W.none
theorem barrierEnter_only (n : Nat) : Only (fun a s R => BarrierEnterIs W n a s (Ret R) (Err R)) (barrierEnter W n) := by same_p barrierEnter BarrierEnterIs []
/-- `Barrier._release`: `self._action()` if `_action` is true, then `_state` is 1 and `_cond.notify_all()` is called. After each exception of these, `self._break()`, and the exception goes on. -/
def BarrierReleaseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let h := fun (exc : O) (s : U) => (
    then! W.call "_._break()" [self];
    h exc s : Prop)
  after action := W.attr "_action" self;
  after b := W.truth action;
  let k := fun (u : Unit) (s : U) => (
    put "_state" self (W.int 1);
    after cond := W.attr "_cond" self;
    then! W.call "_.notify_all()" [cond];
    gives W.none : Prop)
  if b = true then
    then! W.call "_._action()" [self];
    gives ()
  else
    gives ()
theorem barrierRelease_only : Only (fun a s R => BarrierReleaseIs W a s (Ret R) (Err R)) (barrierRelease W) := by same_p barrierRelease BarrierReleaseIs []
/-- `Barrier._wait`: `_cond.wait_for` with a function that asks for `_state != 0`, and the timeout. If it gives false, `self._break()` and a BrokenBarrierError; then a state below 0 is a BrokenBarrierError, and one that is not 1 an AssertionError. None is given. -/
def BarrierWaitInIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2
  after cond := W.attr "_cond" self;
  after wait_for := W.call "_.wait_for(_, _)" [cond, (W.clo "lambda" [self]), timeout];
  after b := W.truth wait_for;
  if b = false then
    then! W.call "_._break()" [self];
    h (W.exc "BrokenBarrierError" []) s
  else
    after state := W.attr "_state" self;
    after b2 := W.test "_ < _" [state, (W.int 0)];
    if b2 = true then
      h (W.exc "BrokenBarrierError" []) s
    else
      after state2 := W.attr "_state" self;
      after b3 := W.test "_ == _" [state2, (W.int 1)];
      if b3 = false then
        h (W.exc "AssertionError" []) s
      else
        gives W.none
theorem barrierWaitIn_only : Only (fun a s R => BarrierWaitInIs W a s (Ret R) (Err R)) (barrierWaitIn W) := by same_p barrierWaitIn BarrierWaitInIs []
/-- `Barrier._wait.lambda`: the function that `_wait` gives to `wait_for`: gives `_state != 0`, whatever object that is. -/
def BarrierWaitInLeftIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after state := W.attr "_state" self;
  after val := W.call "_ != _" [state, (W.int 0)];
  gives val
theorem barrierWaitInLeft_only : Only (fun a s R => BarrierWaitInLeftIs W a s (Ret R) (Err R)) (barrierWaitInLeft W) := by same_p barrierWaitInLeft BarrierWaitInLeftIs []
/-- `Barrier._exit`: If `_count == 0` and `_state` is -1 or 1, `_state` is 0 and `_cond.notify_all()` is called; else nothing changes. -/
def BarrierExitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after count := W.attr "_count" self;
  after b := W.test "_ == _" [count, (W.int 0)];
  if b = true then
    after state := W.attr "_state" self;
    let k := fun (b2 : Bool) (s : U) => (
      if b2 = true then
        put "_state" self (W.int 0);
        after cond := W.attr "_cond" self;
        then! W.call "_.notify_all()" [cond];
        gives W.none
      else
        gives W.none : Prop)
    after b3 := W.test "_ == _" [state, (W.int (-1))];
    if b3 = true then
      gives true
    else
      after b4 := W.test "_ == _" [state, (W.int 1)];
      gives b4
  else
    gives W.none
theorem barrierExit_only : Only (fun a s R => BarrierExitIs W a s (Ret R) (Err R)) (barrierExit W) := by same_p barrierExit BarrierExitIs []
/-- `Barrier.reset`: With `_cond` held: if `_count > 0`, a state of 0 or -2 becomes -1 and another one is kept; else the state is 0. Then `_cond.notify_all()` in each case. -/
def BarrierResetIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cond := W.attr "_cond" self;
  WithE W h cond s k fun _ s k h =>
  after count := W.attr "_count" self;
  after b := W.test "_ > _" [count, (W.int 0)];
  let k := fun (u : Unit) (s : U) => (
    after cond2 := W.attr "_cond" self;
    then! W.call "_.notify_all()" [cond2];
    gives W.none : Prop)
  if b = true then
    after state := W.attr "_state" self;
    after b2 := W.test "_ == _" [state, (W.int 0)];
    if b2 = true then
      put "_state" self (W.int (-1));
      gives ()
    else
      after state2 := W.attr "_state" self;
      after b3 := W.test "_ == _" [state2, (W.int (-2))];
      if b3 = true then
        put "_state" self (W.int (-1));
        gives ()
      else
        gives ()
  else
    put "_state" self (W.int 0);
    gives ()
theorem barrierReset_only : Only (fun a s R => BarrierResetIs W a s (Ret R) (Err R)) (barrierReset W) := by same_p barrierReset BarrierResetIs []
/-- `Barrier.abort`: With `_cond` held, `self._break()`. -/
def BarrierAbortIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after cond := W.attr "_cond" self;
  WithE W h cond s k fun _ s k h =>
  then! W.call "_._break()" [self];
  gives W.none
theorem barrierAbort_only : Only (fun a s R => BarrierAbortIs W a s (Ret R) (Err R)) (barrierAbort W) := by same_p barrierAbort BarrierAbortIs []
/-- `Barrier._break`: `_state` is -2, then `_cond.notify_all()`. -/
def BarrierBreakIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  put "_state" self (W.int (-2));
  after cond := W.attr "_cond" self;
  then! W.call "_.notify_all()" [cond];
  gives W.none
theorem barrierBreak_only : Only (fun a s R => BarrierBreakIs W a s (Ret R) (Err R)) (barrierBreak W) := by same_p barrierBreak BarrierBreakIs []
/-- `Barrier.parties`: Gives `_parties`. -/
def BarrierPartiesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after parties := W.attr "_parties" self;
  gives parties
theorem barrierParties_only : Only (fun a s R => BarrierPartiesIs W a s (Ret R) (Err R)) (barrierParties W) := by same_p barrierParties BarrierPartiesIs []
/-- `Barrier.n_waiting`: `_count` if `_state == 0`, else 0. -/
def BarrierNWaitingIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after state := W.attr "_state" self;
  after b := W.test "_ == _" [state, (W.int 0)];
  if b = true then
    after count := W.attr "_count" self;
    gives count
  else
    gives (W.int 0)
theorem barrierNWaiting_only : Only (fun a s R => BarrierNWaitingIs W a s (Ret R) (Err R)) (barrierNWaiting W) := by same_p barrierNWaiting BarrierNWaitingIs []
/-- `Barrier.broken`: Gives `_state == -2`. -/
def BarrierBrokenIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after state := W.attr "_state" self;
  after val := W.call "_ == _" [state, (W.int (-2))];
  gives val
theorem barrierBroken_only : Only (fun a s R => BarrierBrokenIs W a s (Ret R) (Err R)) (barrierBroken W) := by same_p barrierBroken BarrierBrokenIs []
end
end PyLean.CoreLibs.ThreadMod
