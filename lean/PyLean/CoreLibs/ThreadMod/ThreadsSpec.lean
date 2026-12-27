import PyLean.CoreLibs.ThreadMod.Threads

/-! Lib/threading.py: `Thread`: what each function returns, raises, changes and calls, for every outside -/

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

/-- `_newname`: Gives `name_template % _counter()`; each call takes one number. -/
def NewNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let name_template := a
  after counter := W.call "_counter()" [];
  after val := W.call "_ % _" [name_template, counter];
  gives val
theorem newName_only : Only (fun a s R => NewNameIs W a s (Ret R) (Err R)) (newName W) := by same_p newName NewNameIs []
/-- What the part `threadInitP1` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP1Is (h : O → U → Prop) (daemon : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after b3 := W.truth daemon;
  if b3 = true then
    after daemon_threads_allowed := W.call "_daemon_threads_allowed()" [];
    after b4 := W.truth daemon_threads_allowed;
    gives (!b4)
  else
    gives false
theorem threadInitP1_is {h : O → U → Prop} {daemon : O} {s : U} {k : Bool → U → Prop} : Tries (threadInitP1 W daemon s) k h ↔ ThreadInitP1Is W h daemon s k := by part_p threadInitP1 ThreadInitP1Is []
/-- What the part `threadInitP2` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP2Is (h : O → U → Prop) (b5 : Bool) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  if b5 = true then
    put "_native_id" self W.none;
    gives ()
  else
    gives ()
theorem threadInitP2_is {h : O → U → Prop} {b5 : Bool} {self : O} {s : U} {k : Unit → U → Prop} : Tries (threadInitP2 W b5 self s) k h ↔ ThreadInitP2Is W h b5 self s k := by part_p threadInitP2 ThreadInitP2Is [threadInitP1_is]
/-- What the part `threadInitP3` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP3Is (h : O → U → Prop) (daemon : O) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  if W.isNone daemon = false then
    ThreadInitP1Is W h daemon s fun b2 s =>
    if b2 = true then
      h (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this (sub)interpreter")]) s
    else
      put "_daemonic" self daemon;
      gives ()
  else
    after current_thread := W.call "current_thread()" [];
    after daemon2 := W.attr "daemon" current_thread;
    put "_daemonic" self daemon2;
    gives ()
theorem threadInitP3_is {h : O → U → Prop} {daemon : O} {self : O} {s : U} {k : Unit → U → Prop} : Tries (threadInitP3 W daemon self s) k h ↔ ThreadInitP3Is W h daemon self s k := by part_p threadInitP3 ThreadInitP3Is [threadInitP1_is, threadInitP2_is]
/-- What the part `threadInitP4` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP4Is (h : O → U → Prop) (b : Bool) (name : O) (target : O) (s : U) (k : O → U → Prop) : Prop :=
  if b = true then
    after txt := W.text name;
    gives (W.str txt)
  else
    after name3 := W.call "_newname(_)" [(W.s "Thread-%d")];
    if W.isNone target = false then
      let h := fun (exc : O) (s : U) => (
        if W.isExc "AttributeError" exc = true then
          gives name3
        else
          h exc s : Prop)
      after target_name := W.attr "__name__" target;
      after txt2 := W.text target_name;
      after name4 := W.call "_ += _" [name3, (W.str (cs " (" ++ txt2 ++ cs ")"))];
      gives name4
    else
      gives name3
theorem threadInitP4_is {h : O → U → Prop} {b : Bool} {name : O} {target : O} {s : U} {k : O → U → Prop} : Tries (threadInitP4 W b name target s) k h ↔ ThreadInitP4Is W h b name target s k := by part_p threadInitP4 ThreadInitP4Is [threadInitP1_is, threadInitP2_is, threadInitP3_is]
/-- What the part `threadInitP5` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP5Is (h : O → U → Prop) (kwargs : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone kwargs = true then
    after kwargs3 := W.call "{}" [];
    gives kwargs3
  else
    gives kwargs
theorem threadInitP5_is {h : O → U → Prop} {kwargs : O} {s : U} {k : O → U → Prop} : Tries (threadInitP5 W kwargs s) k h ↔ ThreadInitP5Is W h kwargs s k := by part_p threadInitP5 ThreadInitP5Is [threadInitP1_is, threadInitP2_is, threadInitP3_is, threadInitP4_is]
/-- What the part `threadInitP6` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP6Is (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  after stderr := W.call "_sys.stderr" [];
  put "_stderr" self stderr;
  after make_invoke_excepthook := W.call "_make_invoke_excepthook()" [];
  put "_invoke_excepthook" self make_invoke_excepthook;
  then! W.call "_dangling.add(_)" [self];
  gives W.none
theorem threadInitP6_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (threadInitP6 W self s) k h ↔ ThreadInitP6Is W h self s k := by part_p threadInitP6 ThreadInitP6Is [threadInitP1_is, threadInitP2_is, threadInitP3_is, threadInitP4_is, threadInitP5_is]
/-- What the part `threadInitP7` of the function below does: `k` gets its value and `h` its exception. -/
def ThreadInitP7Is (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  put "_ident" self W.none;
  after HAVE_THREAD_NATIVE_ID := W.call "_HAVE_THREAD_NATIVE_ID" [];
  after b5 := W.truth HAVE_THREAD_NATIVE_ID;
  ThreadInitP2Is W h b5 self s fun u2 s =>
  after ThreadHandle := W.call "_ThreadHandle()" [];
  put "_os_thread_handle" self ThreadHandle;
  after Event := W.call "Event()" [];
  put "_started" self Event;
  put "_initialized" self (W.bool true);
  ThreadInitP6Is W h self s k
theorem threadInitP7_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (threadInitP7 W self s) k h ↔ ThreadInitP7Is W h self s k := by part_p threadInitP7 ThreadInitP7Is [threadInitP1_is, threadInitP2_is, threadInitP3_is, threadInitP4_is, threadInitP5_is, threadInitP6_is]
/-- `Thread.__init__`: A group that is not None: AssertionError(`group argument must be None for now`). `kwargs` None or left out is a new dict. A true name is `str(name)`; else the name is `_newname('Thread-%d')`, and with a target that is not None ` (N)` is added, N its `__name__`, unless an AttributeError comes. `_target`, `_name`, `_args` and `_kwargs` are set. A daemon that is not None: if it is true and `_daemon_threads_allowed()` is not, RuntimeError(`daemon threads are disabled in this (sub)interpreter`), else `_daemonic` is it as it is; None takes `current_thread().daemon`. Then `_context`, `_ident` None, `_native_id` None where `_HAVE_THREAD_NATIVE_ID`, `_os_thread_handle` a new handle, `_started` a new Event, `_initialized` True, `_stderr` `sys.stderr`, `_invoke_excepthook` a new one, and `_dangling.add(self)`, in this order. -/
def ThreadInitIs (a : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let group := a.2.1.getD W.none
  let target := a.2.2.1.getD W.none
  let name := a.2.2.2.1.getD W.none
  let args := a.2.2.2.2.1.getD (W.tup [])
  let kwargs := a.2.2.2.2.2.1.getD W.none
  let daemon := a.2.2.2.2.2.2.1.getD W.none
  let context := a.2.2.2.2.2.2.2.getD W.none
  if W.isNone group = false then
    h (W.exc "AssertionError" [(W.s "group argument must be None for now")]) s
  else
    ThreadInitP5Is W h kwargs s fun kwargs2 s =>
    after b := W.truth name;
    ThreadInitP4Is W h b name target s fun name2 s =>
    put "_target" self target;
    put "_name" self name2;
    put "_args" self args;
    put "_kwargs" self kwargs2;
    ThreadInitP3Is W h daemon self s fun u s =>
    put "_context" self context;
    ThreadInitP7Is W h self s k
theorem threadInit_only : Only (fun a s R => ThreadInitIs W a s (Ret R) (Err R)) (threadInit W) := by same_p threadInit ThreadInitIs [threadInitP1_is, threadInitP2_is, threadInitP3_is, threadInitP4_is, threadInitP5_is, threadInitP6_is, threadInitP7_is]
/-- `Thread._after_fork`: `_started._at_fork_reinit()`. With a `new_ident` that is not None, `_ident` is it, an AssertionError comes if `_os_thread_handle.ident` is not equal to it, and `self._set_native_id()` is called where `_HAVE_THREAD_NATIVE_ID`. Else nothing more. -/
def ThreadAfterForkIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let new_ident := a.2.getD W.none
  after started := W.attr "_started" self;
  then! W.call "_._at_fork_reinit()" [started];
  if W.isNone new_ident = false then
    put "_ident" self new_ident;
    after os_thread_handle := W.attr "_os_thread_handle" self;
    after ident := W.attr "ident" os_thread_handle;
    after b := W.test "_ == _" [ident, new_ident];
    if b = false then
      h (W.exc "AssertionError" []) s
    else
      after HAVE_THREAD_NATIVE_ID := W.call "_HAVE_THREAD_NATIVE_ID" [];
      after b2 := W.truth HAVE_THREAD_NATIVE_ID;
      if b2 = true then
        then! W.call "_._set_native_id()" [self];
        gives W.none
      else
        gives W.none
  else
    gives W.none
theorem threadAfterFork_only : Only (fun a s R => ThreadAfterForkIs W a s (Ret R) (Err R)) (threadAfterFork W) := by same_p threadAfterFork ThreadAfterForkIs []
/-- `Thread.__repr__`: If `_initialized` is false: AssertionError(`Thread.__init__() was not called`). Else `<C(N, S)>` with the name of the class, `_name` and the status: `initial`, `started` if `_started.is_set()`, `stopped` if `_os_thread_handle.is_done()`, then ` daemon` if `_daemonic`, and a blank and `_ident` if that is not None. -/
def ThreadReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() was not called")]) s
  else
    after started := W.attr "_started" self;
    after is_set := W.call "_.is_set()" [started];
    after b2 := W.truth is_set;
    let k := fun (status : O) (s : U) => (
      after os_thread_handle := W.attr "_os_thread_handle" self;
      after is_done := W.call "_.is_done()" [os_thread_handle];
      after b3 := W.truth is_done;
      let k := fun (status2 : O) (s : U) => (
        after daemonic := W.attr "_daemonic" self;
        after b4 := W.truth daemonic;
        let k := fun (status3 : O) (s : U) => (
          after ident := W.attr "_ident" self;
          let k := fun (status5 : O) (s : U) => (
            after class' := W.attr "__class__" self;
            after name := W.attr "__name__" class';
            after txt := W.text name;
            after name2 := W.attr "_name" self;
            after txt2 := W.text name2;
            after txt3 := W.text status5;
            gives (W.str (cs "<" ++ txt ++ cs "(" ++ txt2 ++ cs ", " ++ txt3 ++ cs ")>")) : Prop)
          if W.isNone ident = false then
            after ident2 := W.attr "_ident" self;
            after val := W.call "_ % _" [(W.s " %s"), ident2];
            after status6 := W.call "_ += _" [status3, val];
            gives status6
          else
            gives status3 : Prop)
        if b4 = true then
          after status4 := W.call "_ += _" [status2, (W.s " daemon")];
          gives status4
        else
          gives status2 : Prop)
      if b3 = true then
        gives (W.s "stopped")
      else
        gives status : Prop)
    if b2 = true then
      gives (W.s "started")
    else
      gives (W.s "initial")
theorem threadRepr_only : Only (fun a s R => ThreadReprIs W a s (Ret R) (Err R)) (threadRepr W) := by same_p threadRepr ThreadReprIs []
/-- `Thread.start`: If `_initialized` is false: RuntimeError(`thread.__init__() not called`). If `_started.is_set()`: RuntimeError(`threads can only be started once`). Else `_limbo[self] = self` with `_active_limbo_lock` held. A `_context` None becomes `copy_context()` if the flag `thread_inherit_context` is true, else a new `Context()`. `_start_joinable_thread` gets `self._bootstrap`, the handle and `self.daemon`; after an Exception of it (or of the look-ups for it) the thread is taken out of `_limbo` with the lock held, and the exception goes on; one that is no Exception goes on at once. Then `_started.wait()` without a timeout. -/
def ThreadStartIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "RuntimeError" [(W.s "thread.__init__() not called")]) s
  else
    after started := W.attr "_started" self;
    after is_set := W.call "_.is_set()" [started];
    after b2 := W.truth is_set;
    if b2 = true then
      h (W.exc "RuntimeError" [(W.s "threads can only be started once")]) s
    else
      after active_limbo_lock := W.call "_active_limbo_lock" [];
      let k := fun (u : Unit) (s : U) => (
        after context := W.attr "_context" self;
        let k := fun (u2 : Unit) (s : U) => (
          let k := fun (u3 : Unit) (s : U) => (
            after started2 := W.attr "_started" self;
            then! W.call "_.wait()" [started2];
            gives W.none : Prop)
          let h := fun (exc : O) (s : U) => (
            if W.isExc "Exception" exc = true then
              after active_limbo_lock2 := W.call "_active_limbo_lock" [];
              let k := fun (u4 : Unit) (s : U) => (
                h exc s : Prop)
              WithE W h active_limbo_lock2 s k fun _ s k h =>
              then! W.call "del _[_]" [(W.glob "_limbo"), self];
              gives ()
            else
              h exc s : Prop)
          after bootstrap := W.attr "_bootstrap" self;
          after os_thread_handle := W.attr "_os_thread_handle" self;
          after daemon := W.attr "daemon" self;
          then! W.call "_start_joinable_thread(_, handle=_, daemon=_)" [bootstrap, os_thread_handle, daemon];
          gives () : Prop)
        if W.isNone context = true then
          after thread_inherit_context := W.call "_sys.flags.thread_inherit_context" [];
          after b3 := W.truth thread_inherit_context;
          if b3 = true then
            after copy_context := W.call "_contextvars.copy_context()" [];
            put "_context" self copy_context;
            gives ()
          else
            after Context := W.call "_contextvars.Context()" [];
            put "_context" self Context;
            gives ()
        else
          gives () : Prop)
      WithE W h active_limbo_lock s k fun _ s k h =>
      then! W.call "_[_] = _" [(W.glob "_limbo"), self, self];
      gives ()
theorem threadStart_only : Only (fun a s R => ThreadStartIs W a s (Ret R) (Err R)) (threadStart W) := by same_p threadStart ThreadStartIs []
/-- `Thread.run`: If `_target` is not None it is called as `self._target(*_args, **_kwargs)`; what it gives is dropped. After each outcome `_target`, `_args` and `_kwargs` are deleted. -/
def ThreadRunIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let k0 := k
  let h0 := h
  let k := fun (v0 : O) (s : U) => (
    then! W.call "del _._target" [self];
    then! W.call "del _._args" [self];
    then! W.call "del _._kwargs" [self];
    k0 v0 s : Prop)
  let h := fun (e0 : O) (s : U) => (
    then! W.call "del _._target" [self];
    then! W.call "del _._args" [self];
    then! W.call "del _._kwargs" [self];
    h0 e0 s : Prop)
  after target := W.attr "_target" self;
  if W.isNone target = false then
    after args := W.attr "_args" self;
    after kwargs := W.attr "_kwargs" self;
    then! W.call "_._target(*_, **_)" [self, args, kwargs];
    gives W.none
  else
    gives W.none
theorem threadRun_only : Only (fun a s R => ThreadRunIs W a s (Ret R) (Err R)) (threadRun W) := by same_p threadRun ThreadRunIs []
/-- `Thread._bootstrap`: `self._bootstrap_inner()`. After any exception: if `_daemonic` is true and `_sys` is None, which is so at the end of the interpreter, None is given, else the exception goes on. -/
def ThreadBootstrapIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let h := fun (exc : O) (s : U) => (
    let k := fun (b : Bool) (s : U) => (
      if b = true then
        gives W.none
      else
        h exc s : Prop)
    after daemonic := W.attr "_daemonic" self;
    after b2 := W.truth daemonic;
    if b2 = true then
      after sys := W.call "_sys" [];
      gives (W.isNone sys)
    else
      gives false : Prop)
  then! W.call "_._bootstrap_inner()" [self];
  gives W.none
theorem threadBootstrap_only : Only (fun a s R => ThreadBootstrapIs W a s (Ret R) (Err R)) (threadBootstrap W) := by same_p threadBootstrap ThreadBootstrapIs []
/-- `Thread._set_ident`: `_ident` is `get_ident()`. -/
def ThreadSetIdentIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after get_ident := W.call "get_ident()" [];
  put "_ident" self get_ident;
  gives W.none
theorem threadSetIdent_only : Only (fun a s R => ThreadSetIdentIs W a s (Ret R) (Err R)) (threadSetIdent W) := by same_p threadSetIdent ThreadSetIdentIs []
/-- `Thread._set_native_id`: `_native_id` is `get_native_id()`. -/
def ThreadSetNativeIdIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after get_native_id := W.call "get_native_id()" [];
  put "_native_id" self get_native_id;
  gives W.none
theorem threadSetNativeId_only : Only (fun a s R => ThreadSetNativeIdIs W a s (Ret R) (Err R)) (threadSetNativeId W) := by same_p threadSetNativeId ThreadSetNativeIdIs []
/-- `Thread._set_os_name`: If `_set_name` is None or `_name` is false, nothing. Else `_set_name(self._name)`, whose OSError is ignored; other exceptions go out. -/
def ThreadSetOsNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      gives W.none
    else
      let h := fun (exc : O) (s : U) => (
        if W.isExc "OSError" exc = true then
          gives W.none
        else
          h exc s : Prop)
      after name2 := W.attr "_name" self;
      then! W.call "_set_name(_)" [name2];
      gives W.none : Prop)
  after set_name := W.call "_set_name" [];
  if W.isNone set_name = false then
    after name := W.attr "_name" self;
    after b2 := W.truth name;
    gives (!b2)
  else
    gives true
theorem threadSetOsName_only : Only (fun a s R => ThreadSetOsNameIs W a s (Ret R) (Err R)) (threadSetOsName W) := by same_p threadSetOsName ThreadSetOsNameIs []
/-- `Thread._bootstrap_inner`: `self._set_ident()`, `self._set_native_id()` where `_HAVE_THREAD_NATIVE_ID`, `self._set_os_name()`, `_started.set()`; then with `_active_limbo_lock` held `_active[self._ident] = self` and the thread leaves `_limbo`; `_sys.settrace(_trace_hook)` and `_sys.setprofile(_profile_hook)` for a hook that is true. Then `self._context.run(self.run)`; after any exception of it `self._invoke_excepthook(self)`, and the exception does not go on. In each outcome of all this `self._delete()` is called at the end. -/
def ThreadBootstrapInnerIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let k0 := k
  let h0 := h
  let k := fun (v0 : O) (s : U) => (
    then! W.call "_._delete()" [self];
    k0 v0 s : Prop)
  let h := fun (e0 : O) (s : U) => (
    then! W.call "_._delete()" [self];
    h0 e0 s : Prop)
  then! W.call "_._set_ident()" [self];
  after HAVE_THREAD_NATIVE_ID := W.call "_HAVE_THREAD_NATIVE_ID" [];
  after b := W.truth HAVE_THREAD_NATIVE_ID;
  let k := fun (u : Unit) (s : U) => (
    then! W.call "_._set_os_name()" [self];
    after started := W.attr "_started" self;
    then! W.call "_.set()" [started];
    after active_limbo_lock := W.call "_active_limbo_lock" [];
    let k := fun (u2 : Unit) (s : U) => (
      after trace_hook := W.call "_trace_hook" [];
      after b2 := W.truth trace_hook;
      let k := fun (u3 : Unit) (s : U) => (
        after profile_hook := W.call "_profile_hook" [];
        after b3 := W.truth profile_hook;
        let k := fun (u4 : Unit) (s : U) => (
          let h := fun (exc : O) (s : U) => (
            then! W.call "_._invoke_excepthook(_)" [self, self];
            gives W.none : Prop)
          after context := W.attr "_context" self;
          after run := W.attr "run" self;
          then! W.call "_.run(_)" [context, run];
          gives W.none : Prop)
        if b3 = true then
          after profile_hook2 := W.call "_profile_hook" [];
          then! W.call "_sys.setprofile(_)" [profile_hook2];
          gives ()
        else
          gives () : Prop)
      if b2 = true then
        after trace_hook2 := W.call "_trace_hook" [];
        then! W.call "_sys.settrace(_)" [trace_hook2];
        gives ()
      else
        gives () : Prop)
    WithE W h active_limbo_lock s k fun _ s k h =>
    after ident := W.attr "_ident" self;
    then! W.call "_[_] = _" [(W.glob "_active"), ident, self];
    then! W.call "del _[_]" [(W.glob "_limbo"), self];
    gives () : Prop)
  if b = true then
    then! W.call "_._set_native_id()" [self];
    gives ()
  else
    gives ()
theorem threadBootstrapInner_only : Only (fun a s R => ThreadBootstrapInnerIs W a s (Ret R) (Err R)) (threadBootstrapInner W) := by same_p threadBootstrapInner ThreadBootstrapInnerIs []
/-- `Thread._delete`: With `_active_limbo_lock` held, the entry of `get_ident()` is taken out of `_active`; a KeyError goes out. -/
def ThreadDeleteIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after active_limbo_lock := W.call "_active_limbo_lock" [];
  WithE W h active_limbo_lock s k fun _ s k h =>
  after get_ident := W.call "get_ident()" [];
  then! W.call "del _[_]" [(W.glob "_active"), get_ident];
  gives W.none
theorem threadDelete_only : Only (fun a s R => ThreadDeleteIs W a s (Ret R) (Err R)) (threadDelete W) := by same_p threadDelete ThreadDeleteIs []
/-- `Thread.join`: If `_initialized` is false: RuntimeError(`Thread.__init__() not called`). If `_started.is_set()` is false: RuntimeError(`cannot join thread before it is started`). If it is `current_thread()` itself: RuntimeError(`cannot join current thread`). A timeout that is not None is `max(timeout, 0)`. Then `_os_thread_handle.join(timeout)`; None is given, also after the timeout. -/
def ThreadJoinIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "RuntimeError" [(W.s "Thread.__init__() not called")]) s
  else
    after started := W.attr "_started" self;
    after is_set := W.call "_.is_set()" [started];
    after b2 := W.truth is_set;
    if b2 = false then
      h (W.exc "RuntimeError" [(W.s "cannot join thread before it is started")]) s
    else
      after current_thread := W.call "current_thread()" [];
      if W.same self current_thread = true then
        h (W.exc "RuntimeError" [(W.s "cannot join current thread")]) s
      else
        let k := fun (timeout2 : O) (s : U) => (
          after os_thread_handle := W.attr "_os_thread_handle" self;
          then! W.call "_.join(_)" [os_thread_handle, timeout2];
          gives W.none : Prop)
        if W.isNone timeout = false then
          after timeout3 := W.call "max(_, _)" [timeout, (W.int 0)];
          gives timeout3
        else
          gives timeout
theorem threadJoin_only : Only (fun a s R => ThreadJoinIs W a s (Ret R) (Err R)) (threadJoin W) := by same_p threadJoin ThreadJoinIs []
/-- `Thread.name`: If `_initialized` is false: AssertionError(`Thread.__init__() not called`). Else gives `_name`. -/
def ThreadNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() not called")]) s
  else
    after name := W.attr "_name" self;
    gives name
theorem threadName_only : Only (fun a s R => ThreadNameIs W a s (Ret R) (Err R)) (threadName W) := by same_p threadName ThreadNameIs []
/-- `Thread.name` set: If `_initialized` is false: AssertionError(`Thread.__init__() not called`). Else `_name` is `str(name)`, and if `get_ident() == _ident`, `self._set_os_name()` is called. -/
def ThreadNameSetIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let name := a.2
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() not called")]) s
  else
    after txt := W.text name;
    put "_name" self (W.str txt);
    after get_ident := W.call "get_ident()" [];
    after ident := W.attr "_ident" self;
    after b2 := W.test "_ == _" [get_ident, ident];
    if b2 = true then
      then! W.call "_._set_os_name()" [self];
      gives W.none
    else
      gives W.none
theorem threadNameSet_only : Only (fun a s R => ThreadNameSetIs W a s (Ret R) (Err R)) (threadNameSet W) := by same_p threadNameSet ThreadNameSetIs []
/-- `Thread.ident`: If `_initialized` is false: AssertionError(`Thread.__init__() not called`). Else gives `_ident`. -/
def ThreadIdentIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() not called")]) s
  else
    after ident := W.attr "_ident" self;
    gives ident
theorem threadIdent_only : Only (fun a s R => ThreadIdentIs W a s (Ret R) (Err R)) (threadIdent W) := by same_p threadIdent ThreadIdentIs []
/-- `Thread.native_id`: If `_initialized` is false: AssertionError(`Thread.__init__() not called`). Else gives `_native_id`. -/
def ThreadNativeIdIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() not called")]) s
  else
    after native_id := W.attr "_native_id" self;
    gives native_id
theorem threadNativeId_only : Only (fun a s R => ThreadNativeIdIs W a s (Ret R) (Err R)) (threadNativeId W) := by same_p threadNativeId ThreadNativeIdIs []
/-- `Thread.is_alive`: If `_initialized` is false: AssertionError(`Thread.__init__() not called`). Else what `_started.is_set()` gives if it is false, else the opposite of the truth of `_os_thread_handle.is_done()`. -/
def ThreadIsAliveIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() not called")]) s
  else
    after started := W.attr "_started" self;
    after is_set := W.call "_.is_set()" [started];
    after b2 := W.truth is_set;
    let k := fun (val : O) (s : U) => (
      gives val : Prop)
    if b2 = false then
      gives is_set
    else
      after os_thread_handle := W.attr "_os_thread_handle" self;
      after is_done := W.call "_.is_done()" [os_thread_handle];
      after b3 := W.truth is_done;
      gives (W.bool !b3)
theorem threadIsAlive_only : Only (fun a s R => ThreadIsAliveIs W a s (Ret R) (Err R)) (threadIsAlive W) := by same_p threadIsAlive ThreadIsAliveIs []
/-- `Thread.daemon`: If `_initialized` is false: AssertionError(`Thread.__init__() not called`). Else gives `_daemonic`. -/
def ThreadDaemonIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "AssertionError" [(W.s "Thread.__init__() not called")]) s
  else
    after daemonic := W.attr "_daemonic" self;
    gives daemonic
theorem threadDaemon_only : Only (fun a s R => ThreadDaemonIs W a s (Ret R) (Err R)) (threadDaemon W) := by same_p threadDaemon ThreadDaemonIs []
/-- `Thread.daemon` set: If `_initialized` is false: RuntimeError(`Thread.__init__() not called`). If `daemonic` is true and `_daemon_threads_allowed()` is not: RuntimeError(`daemon threads are disabled in this interpreter`). If `_started.is_set()`: RuntimeError(`cannot set daemon status of active thread`). Else `_daemonic` is the object as it is. -/
def ThreadDaemonSetIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let daemonic := a.2
  after initialized := W.attr "_initialized" self;
  after b := W.truth initialized;
  if b = false then
    h (W.exc "RuntimeError" [(W.s "Thread.__init__() not called")]) s
  else
    let k := fun (b2 : Bool) (s : U) => (
      if b2 = true then
        h (W.exc "RuntimeError" [(W.s "daemon threads are disabled in this interpreter")]) s
      else
        after started := W.attr "_started" self;
        after is_set := W.call "_.is_set()" [started];
        after b5 := W.truth is_set;
        if b5 = true then
          h (W.exc "RuntimeError" [(W.s "cannot set daemon status of active thread")]) s
        else
          put "_daemonic" self daemonic;
          gives W.none : Prop)
    after b3 := W.truth daemonic;
    if b3 = true then
      after daemon_threads_allowed := W.call "_daemon_threads_allowed()" [];
      after b4 := W.truth daemon_threads_allowed;
      gives (!b4)
    else
      gives false
theorem threadDaemonSet_only : Only (fun a s R => ThreadDaemonSetIs W a s (Ret R) (Err R)) (threadDaemonSet W) := by same_p threadDaemonSet ThreadDaemonSetIs []
/-- `Thread.isDaemon`: Warns with DeprecationWarning, `isDaemon() is deprecated, get the daemon attribute instead` and stacklevel 2, and then `self.daemon` is given; if the warning is raised, nothing more is done. -/
def ThreadIsDaemonIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "isDaemon() is deprecated, get the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  after daemon := W.attr "daemon" self;
  gives daemon
theorem threadIsDaemon_only : Only (fun a s R => ThreadIsDaemonIs W a s (Ret R) (Err R)) (threadIsDaemon W) := by same_p threadIsDaemon ThreadIsDaemonIs []
/-- `Thread.setDaemon`: Warns with DeprecationWarning, `setDaemon() is deprecated, set the daemon attribute instead` and stacklevel 2, and then `self.daemon` is set; if the warning is raised, nothing more is done. -/
def ThreadSetDaemonIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let daemonic := a.2
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setDaemon() is deprecated, set the daemon attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  put "daemon" self daemonic;
  gives W.none
theorem threadSetDaemon_only : Only (fun a s R => ThreadSetDaemonIs W a s (Ret R) (Err R)) (threadSetDaemon W) := by same_p threadSetDaemon ThreadSetDaemonIs []
/-- `Thread.getName`: Warns with DeprecationWarning, `getName() is deprecated, get the name attribute instead` and stacklevel 2, and then `self.name` is given; if the warning is raised, nothing more is done. -/
def ThreadGetNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "getName() is deprecated, get the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  after name := W.attr "name" self;
  gives name
theorem threadGetName_only : Only (fun a s R => ThreadGetNameIs W a s (Ret R) (Err R)) (threadGetName W) := by same_p threadGetName ThreadGetNameIs []
/-- `Thread.setName`: Warns with DeprecationWarning, `setName() is deprecated, set the name attribute instead` and stacklevel 2, and then `self.name` is set; if the warning is raised, nothing more is done. -/
def ThreadSetNameIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let name := a.2
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "setName() is deprecated, set the name attribute instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  put "name" self name;
  gives W.none
theorem threadSetName_only : Only (fun a s R => ThreadSetNameIs W a s (Ret R) (Err R)) (threadSetName W) := by same_p threadSetName ThreadSetNameIs []
end
end PyLean.CoreLibs.ThreadMod
