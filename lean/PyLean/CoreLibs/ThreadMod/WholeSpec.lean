import PyLean.CoreLibs.ThreadMod.Whole

/-! Lib/threading.py: the excepthook, `Timer`, the other threads and the functions of the module: what each function returns, raises, changes and calls, for every outside -/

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

/-- `_make_invoke_excepthook`: `excepthook` and `sys.excepthook` are read; if the first is None, RuntimeError(`threading.excepthook is None`), if the second is, RuntimeError(`sys.excepthook is None`). Else a function is given that keeps the two, `sys.exc_info`, `print` and `sys`. That function calls the `excepthook` of the module, or the kept one if it is None now, with `ExceptHookArgs([*exc_info(), thread])`. After an Exception of this, its `__suppress_context__` is True, `Exception in threading.excepthook:` is printed with a flush to `sys.stderr`, or to `thread._stderr` if there is no such file, and `sys.excepthook`, or the kept one if there is none, gets `*exc_info()`; what these raise goes out, and so does an exception that is no Exception. None is given. -/
def MakeInvokeExcepthookIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after old_excepthook := W.call "excepthook" [];
  after old_sys_excepthook := W.call "_sys.excepthook" [];
  if W.isNone old_excepthook = true then
    h (W.exc "RuntimeError" [(W.s "threading.excepthook is None")]) s
  else
    if W.isNone old_sys_excepthook = true then
      h (W.exc "RuntimeError" [(W.s "sys.excepthook is None")]) s
    else
      after local_sys := W.call "_sys" [];
      gives (W.clo "invoke_excepthook" [old_excepthook, old_sys_excepthook, (W.glob "_sys.exc_info"), (W.glob "print"), local_sys])
theorem makeInvokeExcepthook_only : Only (fun a s R => MakeInvokeExcepthookIs W a s (Ret R) (Err R)) (makeInvokeExcepthook W) := by same_p makeInvokeExcepthook MakeInvokeExcepthookIs []
/-- `_make_invoke_excepthook.invoke_excepthook`: the function that is given. The hook is `excepthook` of the module now, or the kept one if that is None; it is called with `ExceptHookArgs([*exc_info(), thread])`. After an Exception of this, its `__suppress_context__` is True, `Exception in threading.excepthook:` is printed with a flush to `local_sys.stderr`, or to `thread._stderr` if there is none, and `local_sys.excepthook`, or the kept one if there is none, gets `*exc_info()`. Another exception goes out. None is given. -/
def InvokeExcepthookIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let old_excepthook := a.1
  let old_sys_excepthook := a.2.1
  let sys_exc_info := a.2.2.1
  let local_print := a.2.2.2.1
  let local_sys := a.2.2.2.2.1
  let thread := a.2.2.2.2.2
  let h := fun (exc : O) (s : U) => (
    if W.isExc "Exception" exc = true then
      put "__suppress_context__" exc (W.bool true);
      let k := fun (b : Bool) (s : U) => (
        let k := fun (stderr2 : O) (s : U) => (
          then! W.call "_(_, file=_, flush=_)" [local_print, (W.s "Exception in threading.excepthook:"), stderr2, (W.bool true)];
          let k := fun (b2 : Bool) (s : U) => (
            let k := fun (sys_excepthook : O) (s : U) => (
              after val := W.call "_()" [sys_exc_info];
              then! W.call "_(*_)" [sys_excepthook, val];
              gives W.none : Prop)
            if b2 = true then
              after sys_excepthook2 := W.attr "excepthook" local_sys;
              gives sys_excepthook2
            else
              gives old_sys_excepthook : Prop)
          if W.isNone local_sys = false then
            after excepthook := W.attr "excepthook" local_sys;
            gives (!W.isNone excepthook)
          else
            gives false : Prop)
        if b = true then
          after stderr4 := W.attr "stderr" local_sys;
          gives stderr4
        else
          after stderr5 := W.attr "_stderr" thread;
          gives stderr5 : Prop)
      if W.isNone local_sys = false then
        after stderr := W.attr "stderr" local_sys;
        gives (!W.isNone stderr)
      else
        gives false
    else
      h exc s : Prop)
  after hook := W.call "excepthook" [];
  let k := fun (hook2 : O) (s : U) => (
    after val2 := W.call "_()" [sys_exc_info];
    after items := W.items val2;
    after args := W.call "ExceptHookArgs(_)" [(W.lst (items ++ [thread]))];
    then! W.call "_(_)" [hook2, args];
    gives W.none : Prop)
  if W.isNone hook = true then
    gives old_excepthook
  else
    gives hook
theorem invokeExcepthook_only : Only (fun a s R => InvokeExcepthookIs W a s (Ret R) (Err R)) (invokeExcepthook W) := by same_p invokeExcepthook InvokeExcepthookIs []
/-- `Timer.__init__`: `Thread.__init__(self)`, then `interval`, `function`, `args` and `kwargs`, where a None or one that is left out is a new list or a new dict, and `finished` a new Event. -/
def TimerInitIs (a : O × O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let interval := a.2.1
  let function := a.2.2.1
  let args := a.2.2.2.1.getD W.none
  let kwargs := a.2.2.2.2.getD W.none
  then! W.call "Thread.__init__(_)" [self];
  put "interval" self interval;
  put "function" self function;
  let k := fun (val : O) (s : U) => (
    put "args" self val;
    let k := fun (val2 : O) (s : U) => (
      put "kwargs" self val2;
      after Event := W.call "Event()" [];
      put "finished" self Event;
      gives W.none : Prop)
    if W.isNone kwargs = false then
      gives kwargs
    else
      after x'2 := W.call "{}" [];
      gives x'2 : Prop)
  if W.isNone args = false then
    gives args
  else
    after x' := W.call "[]" [];
    gives x'
theorem timerInit_only : Only (fun a s R => TimerInitIs W a s (Ret R) (Err R)) (timerInit W) := by same_p timerInit TimerInitIs []
/-- `Timer.cancel`: `finished.set()`. -/
def TimerCancelIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after finished := W.attr "finished" self;
  then! W.call "_.set()" [finished];
  gives W.none
theorem timerCancel_only : Only (fun a s R => TimerCancelIs W a s (Ret R) (Err R)) (timerCancel W) := by same_p timerCancel TimerCancelIs []
/-- `Timer.run`: `finished.wait(interval)`, whose answer is not looked at; if `finished.is_set()` is false then, `self.function(*args, **kwargs)`; then `finished.set()`. An exception of the function goes out before that. -/
def TimerRunIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after finished := W.attr "finished" self;
  after interval := W.attr "interval" self;
  then! W.call "_.wait(_)" [finished, interval];
  after finished2 := W.attr "finished" self;
  after is_set := W.call "_.is_set()" [finished2];
  after b := W.truth is_set;
  let k := fun (u : Unit) (s : U) => (
    after finished3 := W.attr "finished" self;
    then! W.call "_.set()" [finished3];
    gives W.none : Prop)
  if b = false then
    after args := W.attr "args" self;
    after kwargs := W.attr "kwargs" self;
    then! W.call "_.function(*_, **_)" [self, args, kwargs];
    gives ()
  else
    gives ()
theorem timerRun_only : Only (fun a s R => TimerRunIs W a s (Ret R) (Err R)) (timerRun W) := by same_p timerRun TimerRunIs []
/-- `_MainThread.__init__`: `Thread.__init__(self, name='MainThread', daemon=False)`, `_started.set()`, `_ident` is `_get_main_thread_ident()`, `_os_thread_handle` is `_make_thread_handle(self._ident)`, `self._set_native_id()` where `_HAVE_THREAD_NATIVE_ID`, and with `_active_limbo_lock` held `_active[self._ident] = self`. -/
def MainThreadInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  then! W.call "Thread.__init__(_, name=_, daemon=_)" [self, (W.s "MainThread"), (W.bool false)];
  after started := W.attr "_started" self;
  then! W.call "_.set()" [started];
  after get_main_thread_ident := W.call "_get_main_thread_ident()" [];
  put "_ident" self get_main_thread_ident;
  after ident := W.attr "_ident" self;
  after make_thread_handle := W.call "_make_thread_handle(_)" [ident];
  put "_os_thread_handle" self make_thread_handle;
  after HAVE_THREAD_NATIVE_ID := W.call "_HAVE_THREAD_NATIVE_ID" [];
  after b := W.truth HAVE_THREAD_NATIVE_ID;
  let k := fun (u : Unit) (s : U) => (
    after active_limbo_lock := W.call "_active_limbo_lock" [];
    WithE W h active_limbo_lock s k fun _ s k h =>
    after ident2 := W.attr "_ident" self;
    then! W.call "_[_] = _" [(W.glob "_active"), ident2, self];
    gives W.none : Prop)
  if b = true then
    then! W.call "_._set_native_id()" [self];
    gives ()
  else
    gives ()
theorem mainThreadInit_only : Only (fun a s R => MainThreadInitIs W a s (Ret R) (Err R)) (mainThreadInit W) := by same_p mainThreadInit MainThreadInitIs []
/-- `_DeleteDummyThreadOnDel.__init__`: `_dummy_thread` is the thread, `_tident` its `ident`, and `_thread_local_info._track_dummy_thread_ref` is this object, so that it lives as long as the thread. -/
def DummyGuardInitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let dummy_thread := a.2
  put "_dummy_thread" self dummy_thread;
  after ident := W.attr "ident" dummy_thread;
  put "_tident" self ident;
  put "_track_dummy_thread_ref" (W.glob "_thread_local_info") self;
  gives W.none
theorem dummyGuardInit_only : Only (fun a s R => DummyGuardInitIs W a s (Ret R) (Err R)) (dummyGuardInit W) := by same_p dummyGuardInit DummyGuardInitIs []
/-- `_DeleteDummyThreadOnDel.__del__`: With `_active_limbo_lock` held: if `_active.get(self._tident)` is `_dummy_thread` itself, `_active.pop(self._tident, None)`. The lock and the dict are those of the time when the module was loaded, if no others are given. -/
def DummyGuardDelIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let active_limbo_lock := a.2.1.getD (W.glob "_active_limbo_lock")
  let active := a.2.2.getD (W.glob "_active")
  WithE W h active_limbo_lock s k fun _ s k h =>
  after tident := W.attr "_tident" self;
  after get := W.call "_.get(_)" [active, tident];
  after dummy_thread := W.attr "_dummy_thread" self;
  if W.same get dummy_thread = true then
    after tident2 := W.attr "_tident" self;
    then! W.call "_.pop(_, _)" [active, tident2, W.none];
    gives W.none
  else
    gives W.none
theorem dummyGuardDel_only : Only (fun a s R => DummyGuardDelIs W a s (Ret R) (Err R)) (dummyGuardDel W) := by same_p dummyGuardDel DummyGuardDelIs []
/-- `_DummyThread.__init__`: `Thread.__init__(self, name=_newname('Dummy-%d'), daemon=_daemon_threads_allowed())`, `_started.set()`, `self._set_ident()`, `_os_thread_handle` is `_make_thread_handle(self._ident)`, `self._set_native_id()` where `_HAVE_THREAD_NATIVE_ID`, with `_active_limbo_lock` held `_active[self._ident] = self`, and then `_DeleteDummyThreadOnDel(self)`. -/
def DummyThreadInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after newname := W.call "_newname(_)" [(W.s "Dummy-%d")];
  after daemon_threads_allowed := W.call "_daemon_threads_allowed()" [];
  then! W.call "Thread.__init__(_, name=_, daemon=_)" [self, newname, daemon_threads_allowed];
  after started := W.attr "_started" self;
  then! W.call "_.set()" [started];
  then! W.call "_._set_ident()" [self];
  after ident := W.attr "_ident" self;
  after make_thread_handle := W.call "_make_thread_handle(_)" [ident];
  put "_os_thread_handle" self make_thread_handle;
  after HAVE_THREAD_NATIVE_ID := W.call "_HAVE_THREAD_NATIVE_ID" [];
  after b := W.truth HAVE_THREAD_NATIVE_ID;
  let k := fun (u : Unit) (s : U) => (
    after active_limbo_lock := W.call "_active_limbo_lock" [];
    let k := fun (u2 : Unit) (s : U) => (
      then! W.call "_DeleteDummyThreadOnDel(_)" [self];
      gives W.none : Prop)
    WithE W h active_limbo_lock s k fun _ s k h =>
    after ident2 := W.attr "_ident" self;
    then! W.call "_[_] = _" [(W.glob "_active"), ident2, self];
    gives () : Prop)
  if b = true then
    then! W.call "_._set_native_id()" [self];
    gives ()
  else
    gives ()
theorem dummyThreadInit_only : Only (fun a s R => DummyThreadInitIs W a s (Ret R) (Err R)) (dummyThreadInit W) := by same_p dummyThreadInit DummyThreadInitIs []
/-- `_DummyThread.is_alive`: True if `_os_thread_handle.is_done()` is false and `_started.is_set()` true; else RuntimeError(`thread is not alive`). -/
def DummyThreadIsAliveIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      gives (W.bool true)
    else
      h (W.exc "RuntimeError" [(W.s "thread is not alive")]) s : Prop)
  after os_thread_handle := W.attr "_os_thread_handle" self;
  after is_done := W.call "_.is_done()" [os_thread_handle];
  after b2 := W.truth is_done;
  if b2 = false then
    after started := W.attr "_started" self;
    after is_set := W.call "_.is_set()" [started];
    after b3 := W.truth is_set;
    gives b3
  else
    gives false
theorem dummyThreadIsAlive_only : Only (fun a s R => DummyThreadIsAliveIs W a s (Ret R) (Err R)) (dummyThreadIsAlive W) := by same_p dummyThreadIsAlive DummyThreadIsAliveIs []
/-- `_DummyThread.join`: RuntimeError(`cannot join a dummy thread`), whatever the object and the timeout are, and nothing changes. The body is constant. -/
def DummyThreadJoinIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let timeout := a.2.getD W.none
  h (W.exc "RuntimeError" [(W.s "cannot join a dummy thread")]) s
theorem dummyThreadJoin_only : Only (fun a s R => DummyThreadJoinIs W a s (Ret R) (Err R)) (dummyThreadJoin W) := by same_p dummyThreadJoin DummyThreadJoinIs []
/-- `_DummyThread._after_fork`: With a `new_ident` that is not None, `__class__` is `_MainThread`, `_name` `MainThread` and `_daemonic` False. Then `Thread._after_fork(self, new_ident=new_ident)` in each case. -/
def DummyThreadAfterForkIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let new_ident := a.2.getD W.none
  let k := fun (u : Unit) (s : U) => (
    then! W.call "Thread._after_fork(_, new_ident=_)" [self, new_ident];
    gives W.none : Prop)
  if W.isNone new_ident = false then
    put "__class__" self (W.glob "_MainThread");
    put "_name" self (W.s "MainThread");
    put "_daemonic" self (W.bool false);
    gives ()
  else
    gives ()
theorem dummyThreadAfterFork_only : Only (fun a s R => DummyThreadAfterForkIs W a s (Ret R) (Err R)) (dummyThreadAfterFork W) := by same_p dummyThreadAfterFork DummyThreadAfterForkIs []
/-- `current_thread`: Gives `_active[get_ident()]`; after a KeyError of this a new `_DummyThread()`. -/
def CurrentThreadIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let h := fun (exc : O) (s : U) => (
    if W.isExc "KeyError" exc = true then
      after DummyThread := W.call "_DummyThread()" [];
      gives DummyThread
    else
      h exc s : Prop)
  after get_ident := W.call "get_ident()" [];
  after item := W.call "_[_]" [(W.glob "_active"), get_ident];
  gives item
theorem currentThread_only : Only (fun a s R => CurrentThreadIs W a s (Ret R) (Err R)) (currentThread W) := by same_p currentThread CurrentThreadIs []
/-- `currentThread`: Warns with DeprecationWarning, `currentThread() is deprecated, use current_thread() instead` and stacklevel 2, and then what `current_thread()` gives is given; if the warning is raised, nothing more is done. -/
def CurrentThreadOldIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "currentThread() is deprecated, use current_thread() instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  after current_thread := W.call "current_thread()" [];
  gives current_thread
theorem currentThreadOld_only : Only (fun a s R => CurrentThreadOldIs W a s (Ret R) (Err R)) (currentThreadOld W) := by same_p currentThreadOld CurrentThreadOldIs []
/-- `active_count`: With `_active_limbo_lock` held, the sizes of `_active` and `_limbo` together. -/
def ActiveCountIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after active_limbo_lock := W.call "_active_limbo_lock" [];
  WithE W h active_limbo_lock s k fun _ s k h =>
  after len := W.num "len(_)" [(W.glob "_active")];
  after len2 := W.num "len(_)" [(W.glob "_limbo")];
  after val := W.call "_ + _" [(W.int len), (W.int len2)];
  gives val
theorem activeCount_only : Only (fun a s R => ActiveCountIs W a s (Ret R) (Err R)) (activeCount W) := by same_p activeCount ActiveCountIs []
/-- `activeCount`: Warns with DeprecationWarning, `activeCount() is deprecated, use active_count() instead` and stacklevel 2, and then what `active_count()` gives is given; if the warning is raised, nothing more is done. -/
def ActiveCountOldIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after warnings := W.call "import warnings" [];
  then! W.call "_.warn(_, _, stacklevel=_)" [warnings, (W.s "activeCount() is deprecated, use active_count() instead"), (W.glob "DeprecationWarning"), (W.int 2)];
  after active_count := W.call "active_count()" [];
  gives active_count
theorem activeCountOld_only : Only (fun a s R => ActiveCountOldIs W a s (Ret R) (Err R)) (activeCountOld W) := by same_p activeCountOld ActiveCountOldIs []
/-- `_enumerate`: The list of the values of `_active` and after it that of `_limbo`; the lock is not taken. -/
def EnumerateInnerIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after values := W.call "_active.values()" [];
  after list := W.call "list(_)" [values];
  after values2 := W.call "_limbo.values()" [];
  after list2 := W.call "list(_)" [values2];
  after val := W.call "_ + _" [list, list2];
  gives val
theorem enumerateInner_only : Only (fun a s R => EnumerateInnerIs W a s (Ret R) (Err R)) (enumerateInner W) := by same_p enumerateInner EnumerateInnerIs []
/-- `enumerate`: With `_active_limbo_lock` held, the list of the values of `_active` and after it that of `_limbo`. -/
def EnumerateAllIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after active_limbo_lock := W.call "_active_limbo_lock" [];
  WithE W h active_limbo_lock s k fun _ s k h =>
  after values := W.call "_active.values()" [];
  after list := W.call "list(_)" [values];
  after values2 := W.call "_limbo.values()" [];
  after list2 := W.call "list(_)" [values2];
  after val := W.call "_ + _" [list, list2];
  gives val
theorem enumerateAll_only : Only (fun a s R => EnumerateAllIs W a s (Ret R) (Err R)) (enumerateAll W) := by same_p enumerateAll EnumerateAllIs []
/-- `_register_atexit`: If `_SHUTTING_DOWN` is true: RuntimeError(`can't register atexit after shutdown`). Else a function that keeps `func`, `arg` and `kwargs` is put at the end of `_threading_atexits`; it calls `func(*arg, **kwargs)`. -/
def RegisterAtexitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a.1
  let arg := a.2.1
  let kwargs := a.2.2
  after SHUTTING_DOWN := W.call "_SHUTTING_DOWN" [];
  after b := W.truth SHUTTING_DOWN;
  if b = true then
    h (W.exc "RuntimeError" [(W.s "can't register atexit after shutdown")]) s
  else
    then! W.call "_threading_atexits.append(_)" [(W.clo "lambda" [func, arg, kwargs])];
    gives W.none
theorem registerAtexit_only : Only (fun a s R => RegisterAtexitIs W a s (Ret R) (Err R)) (registerAtexit W) := by same_p registerAtexit RegisterAtexitIs []
/-- `_register_atexit.lambda`: the function that is stored: gives `func(*arg, **kwargs)`. -/
def RegisterAtexitCallIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let func := a.1
  let arg := a.2.1
  let kwargs := a.2.2
  after val := W.call "_(*_, **_)" [func, arg, kwargs];
  gives val
theorem registerAtexitCall_only : Only (fun a s R => RegisterAtexitCallIs W a s (Ret R) (Err R)) (registerAtexitCall W) := by same_p registerAtexitCall RegisterAtexitCallIs []
/-- `_shutdown`: If `_main_thread._os_thread_handle.is_done()` and `_is_main_interpreter()` are true, `_thread_shutdown()` is given and nothing else is done. Else `_SHUTTING_DOWN` is True, each function of `reversed(_threading_atexits)` is called, `_main_thread._os_thread_handle._set_done()` if `_is_main_interpreter()`, and then `_thread_shutdown()`; None is given. An exception of one of the functions ends it all. -/
def ShutdownAllIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      after thread_shutdown := W.call "_thread_shutdown()" [];
      gives thread_shutdown
    else
      then! W.call "_SHUTTING_DOWN = _" [(W.bool true)];
      after reversed := W.call "reversed(_)" [(W.glob "_threading_atexits")];
      Over W h n reversed () (fun (u : Unit) atexit_call s k =>
        then! W.call "_()" [atexit_call];
        gives ()) s fun u2 s =>
      after is_main_interpreter2 := W.call "_is_main_interpreter()" [];
      after b4 := W.truth is_main_interpreter2;
      let k := fun (u3 : Unit) (s : U) => (
        then! W.call "_thread_shutdown()" [];
        gives W.none : Prop)
      if b4 = true then
        then! W.call "_main_thread._os_thread_handle._set_done()" [];
        gives ()
      else
        gives () : Prop)
  after is_done := W.call "_main_thread._os_thread_handle.is_done()" [];
  after b2 := W.truth is_done;
  if b2 = true then
    after is_main_interpreter := W.call "_is_main_interpreter()" [];
    after b3 := W.truth is_main_interpreter;
    gives b3
  else
    gives false
theorem shutdownAll_only (n : Nat) : Only (fun a s R => ShutdownAllIs W n a s (Ret R) (Err R)) (shutdownAll W n) := by same_p shutdownAll ShutdownAllIs []
/-- `main_thread`: Gives `_main_thread` as it is. -/
def MainThreadIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after main_thread := W.call "_main_thread" [];
  gives main_thread
theorem mainThread_only : Only (fun a s R => MainThreadIs W a s (Ret R) (Err R)) (mainThread W) := by same_p mainThread MainThreadIs []
/-- `_after_fork`: `_active_limbo_lock` is a new `RLock()`; the thread is `_active[get_ident()]`, or a new `_MainThread()` after a KeyError, and becomes `_main_thread`. With the new lock held: over the set of `_enumerate()` with `_dangling` added, this thread gets `_after_fork(new_ident=get_ident())` and is the entry of that ident in a new dict, each other one gets `_after_fork()`; then `_limbo` and `_active` are cleared and `_active` gets the new dict; if it has not one entry, an AssertionError. -/
def AfterForkAllIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after RLock := W.call "RLock()" [];
  then! W.call "_active_limbo_lock = _" [RLock];
  after new_active := W.call "{}" [];
  let k := fun (current : O) (s : U) => (
    then! W.call "_main_thread = _" [current];
    after active_limbo_lock := W.call "_active_limbo_lock" [];
    WithE W h active_limbo_lock s k fun _ s k h =>
    after enumerate := W.call "_enumerate()" [];
    after threads := W.call "set(_)" [enumerate];
    then! W.call "_.update(_)" [threads, (W.glob "_dangling")];
    Over W h n threads () (fun (u : Unit) thread s k =>
      if W.same thread current = true then
        after ident := W.call "get_ident()" [];
        then! W.call "_._after_fork(new_ident=_)" [thread, ident];
        then! W.call "_[_] = _" [new_active, ident, thread];
        gives ()
      else
        then! W.call "_._after_fork()" [thread];
        gives ()) s fun u2 s =>
    then! W.call "_limbo.clear()" [];
    then! W.call "_active.clear()" [];
    then! W.call "_active.update(_)" [new_active];
    after len := W.num "len(_)" [(W.glob "_active")];
    after b := W.test "_ == _" [(W.int len), (W.int 1)];
    if b = false then
      h (W.exc "AssertionError" []) s
    else
      gives W.none : Prop)
  let h := fun (exc : O) (s : U) => (
    if W.isExc "KeyError" exc = true then
      after current2 := W.call "_MainThread()" [];
      gives current2
    else
      h exc s : Prop)
  after get_ident := W.call "get_ident()" [];
  after current3 := W.call "_[_]" [(W.glob "_active"), get_ident];
  gives current3
theorem afterForkAll_only (n : Nat) : Only (fun a s R => AfterForkAllIs W n a s (Ret R) (Err R)) (afterForkAll W n) := by same_p afterForkAll AfterForkAllIs []
end
end PyLean.CoreLibs.ThreadMod
