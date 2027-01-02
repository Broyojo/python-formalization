import PyLean.CoreLibs.Sgh.Loop

/-!
The handlers of signals of Modules/signalmodule.c of CPython 3.15.2, the functions that wait for a signal with its siginfo_t, and the module _signal, as they are compiled for 64-bit Linux with glibc on x86-64, where Py_NSIG is 65; and _Py_Sigset_Converter() of Modules/posixmodule.c.

The state has the fields of _PyRuntime.signals, those of the state of the module, errno, and a rest of which nothing is known here. Each call out of these functions is a `Call` with its arguments; the world says what it answers, and it can change each part of the state: a handler can call signal.signal(), and a signal can come at any call. Objects are numbers, 0 is NULL and 1 is None.
-/

namespace PyLean.CoreLibs.Sgh
open PyLean.CoreLibs.Loop

abbrev Obj := Nat
def NONE : Obj := 1

/-- _PyRuntime.signals.handlers[i] -/
structure H where
  tripped : Int := 0
  func : Obj := 0
  deriving DecidableEq, Repr
structure M (S : Type) where
  /-- handlers, 65 of them, is_tripped, wakeup.fd, wakeup.warn_on_full_buffer, default_handler and ignore_handler of _PyRuntime.signals -/
  hs : List H
  isTripped : Int
  fd : Int
  warn : Int
  dfl : Obj
  ign : Obj
  /-- default_handler, ignore_handler, itimer_error and siginfo_type of the state of the module -/
  mdfl : Obj
  mign : Obj
  timer : Obj
  info : Obj
  errno : Int
  rest : S
  deriving DecidableEq

/-- What a signal does in C: SIG_DFL, SIG_IGN or signal_handler() -/
inductive Act where | dfl | ign | handler
  deriving DecidableEq

inductive Call where
  /-- _Py_ThreadCanHandleSignals(interp), _Py_IsMainInterpreter(interp) -/
  | canHandle | mainInterp
  /-- The exceptions: with a class and a text; PyErr_SetFromErrno(PyExc_OSError) with errno as it is; PyErr_FormatUnraisable(); PyErr_GetRaisedException(), PyErr_SetRaisedException(); PyErr_Occurred(); PyErr_WarnFormat(PyExc_RuntimeWarning, 1, text) -/
  | raise (cls text : String) | fromErrno (e : Int) | unraisable (text : String) | getRaised | setRaised (o : Obj) | occurred | warn (text : String)
  /-- PyCallable_Check(), Py_NewRef(), Py_DECREF(), PyLong_FromLong(), _PyLong_FromUid(), PyLong_FromVoidPtr() -/
  | callable (o : Obj) | incref (o : Obj) | decref (o : Obj) | long (n : Int) | uid (n : Int) | voidPtr (n : Int)
  /-- PyOS_setsig(n, act), PyOS_getsig(n) -/
  | setsig (n : Nat) (a : Act) | getsig (n : Nat)
  /-- _PyThreadState_GetFrame(), _PyFrame_GetFrameObject(), Py_BuildValue("(iO)", i, o), _PyObject_Call(tstate, f, args, NULL) -/
  | frame | frameObject (f : Obj) | args (i : Nat) (o : Obj) | call (f args : Obj)
  /-- _PyEval_SignalReceived(), _Py_write_noraise(fd, &byte, 1), _PyEval_AddPendingCall(main interpreter, report_wakeup_write_error, errno, _Py_PENDING_MAINTHREADONLY) -/
  | received | write (fd : Int) (byte : Nat) | pending (e : Int)
  /-- PyLong_AsInt(), _Py_fstat(fd, &status), _Py_get_blocking(fd) -/
  | asInt (o : Obj) | fstat (fd : Int) | blocking (fd : Int)
  /-- tstate->eval_breaker, _Py_unset_eval_breaker_bit(tstate, _PY_GC_SCHEDULED_BIT), _Py_RunGC(), _PyEval_RaiseAsyncExc(), _PyRunRemoteDebugger() -/
  | breaker | unsetGC | runGC | raiseAsync | remote
  /-- The module: PyImport_ImportModule(), _PyModule_GetState(), PyModule_AddIntConstant(), PyModule_GetDict(), PyDict_SetItemString(), PyMapping_GetItemString(), PyErr_NewException(name, PyExc_OSError, NULL), PyStructSequence_NewType(), PyModule_AddType(), PyModuleDef_Init() -/
  | import (name : String) | moduleState (m : Obj) | intConst (m : Obj) (name : String) (v : Int) | dict (m : Obj) | setItem (d : Obj) (name : String) (o : Obj) | getItem (d : Obj) (name : String)
  | newException (name : String) | newStructType (name : String) | addType (m t : Obj) | defInit (name : String)
  /-- PyStructSequence_New(type), PyStructSequence_SET_ITEM(o, i, v) -/
  | structNew (t : Obj) | slot (o : Obj) (i : Nat) (v : Obj)
  /-- Py_BEGIN_ALLOW_THREADS, Py_END_ALLOW_THREADS, sigwaitinfo(&set, &si), sigtimedwait(&set, &si, &ts) -/
  | detach | attach | sigwaitinfo (mask : Nat) | sigtimedwait (mask : Nat) (sec nsec : Int)
  /-- _PyTime_FromSecondsObject(&t, o, round), _PyDeadline_Init(), _PyDeadline_Get(), _PyTime_AsTimespec(t, &ts) -/
  | fromSeconds (o : Obj) (round : Int) | deadlineInit (t : Int) | deadlineGet (d : Int) | asTimespec (t : Int)
  /-- sigemptyset(mask), sigaddset(mask, n), PyObject_GetIter(), PyIter_Next(), PyLong_AsLongAndOverflow(o, &overflow) -/
  | emptyset | addSig (n : Int) | iter (o : Obj) | next (it : Obj) | asLong (o : Obj)
  deriving DecidableEq

/-- What a call answers: its result, and what it stores -/
structure Ans where
  r : Int := 0
  a : Int := 0
  b : Int := 0
  c : Int := 0
  d : Int := 0
  e : Int := 0
  f : Int := 0
  deriving DecidableEq

structure World (S : Type) where
  ask : Call → M S → Ans × M S
  /-- The value of an object of just the type int -/
  int : Obj → Option Int
variable {S : Type} (W : World S)
def World.act (c : Call) (m : M S) : M S := (W.ask c m).2
/-- A call that gives an object -/
def World.obj (c : Call) (m : M S) : Obj × M S := let (a, m) := W.ask c m; (a.r.toNat, m)
/-- An exception with NULL as the result -/
def World.fail (cls text : String) (m : M S) : Obj × M S := (0, W.act (.raise cls text) m)

def SIGINT : Nat := 2
def SIGPIPE : Nat := 13
def SIGXFSZ : Nat := 25
def EAGAIN : Int := 11
def EINTR : Int := 4
def EINVAL : Int := 22
/-- The numbers from 1 to Py_NSIG - 1 -/
def signals : List Nat := (List.range 64).map (· + 1)

/-- Handlers[i].tripped and its store -/
def M.tripped (m : M S) (i : Nat) : Int := (m.hs.getD i {}).tripped
def M.trip (m : M S) (i : Nat) (v : Int) : M S := { m with hs := m.hs.set i { m.hs.getD i {} with tripped := v } }
/-- signalmodule.c:128-132 -/
def getHandler (i : Nat) (m : M S) : Obj := (m.hs.getD i {}).func
/-- signalmodule.c:134-140 -/
def setHandler (i : Nat) (func : Obj) (m : M S) : M S := { m with hs := m.hs.set i { m.hs.getD i {} with func := func } }
/-- signalmodule.c:153-165: PyObject_RichCompareBool() of two ints is the comparison of their values. -/
def compareHandler (func action : Obj) : Bool :=
  if func = 0 ∨ action = 0 then false
  else match W.int func with
    | none => false
    | some a => W.int action = some a

/-- signalmodule.c:232-243 -/
def reportWrite (data : Int) (m : M S) : Int × M S :=
  let save := m.errno
  let m := { m with errno := data }
  let (exc, m) := W.obj .getRaised m
  let m := W.act (.fromErrno m.errno) m
  let m := W.act (.unraisable "Exception ignored while trying to write to the signal wakeup fd") m
  let m := W.act (.setRaised exc) m
  (0, { m with errno := save })
/-- signalmodule.c:264-336 -/
def tripSignal (n : Nat) (m : M S) : M S :=
  let m := { m.trip n 1 with isTripped := 1 }
  let m := W.act .received m
  let fd := m.fd
  if fd ≠ -1 then
    let (rc, m) := W.ask (.write fd (n % 256)) m
    if rc.r < 0 then
      if m.warn ≠ 0 ∨ m.errno ≠ EAGAIN then W.act (.pending m.errno) m else m
    else m
  else m
/-- signalmodule.c:339-369 -/
def signalHandler (n : Nat) (m : M S) : M S :=
  let save := m.errno
  { tripSignal W n m with errno := save }

/-- signalmodule.c:1825-1882, the loop over the signals that are left: -1 when a handler fails -/
def checkLoop (frame : Obj) : List Nat → M S → Int × M S
  | [], m => (0, m)
  | i :: l, m =>
    if m.tripped i = 0 then checkLoop frame l m
    else
      let m := m.trip i 0
      let func := getHandler i m
      if func = 0 ∨ func = NONE ∨ compareHandler W func m.ign ∨ compareHandler W func m.dfl then
        let m := W.act (.raise "OSError" s!"Signal {i} ignored due to race condition") m
        checkLoop frame l (W.act (.unraisable "Exception ignored while calling signal handler") m)
      else
        let (arglist, m) :=
          if frame = 0 then W.obj (.args i NONE) m
          else
            let (f, m) := W.obj (.frameObject frame) m
            if f ≠ 0 then W.obj (.args i f) m else (0, m)
        let (result, m) :=
          if arglist ≠ 0 then
            let (result, m) := W.obj (.call func arglist) m
            (result, W.act (.decref arglist) m)
          else (0, m)
        if result = 0 then (-1, { m with isTripped := 1 })
        else checkLoop frame l (W.act (.decref result) m)
/-- signalmodule.c:1801-1885 -/
def checkTstate (m : M S) : Int × M S :=
  if m.isTripped = 0 then (0, m)
  else
    let m := { m with isTripped := 0 }
    let (frame, m) := W.obj .frame m
    checkLoop W frame signals m
/-- signalmodule.c:1890-1894 -/
def checkPrivate (m : M S) : Int × M S := checkTstate W m
/-- signalmodule.c:1764-1796 -/
def checkSignals (m : M S) : Int × M S :=
  let (breaker, m) := W.ask .breaker m
  let m := if breaker.a.toNat.testBit 4 then W.act .runGC (W.act .unsetGC m) else m
  let (failed, m) := if breaker.a.toNat.testBit 3 then (let (e, m) := W.ask .raiseAsync m; (decide (e.r < 0), m)) else (false, m)
  if failed then (-1, m)
  else
    let m := W.act .remote m
    let (can, m) := W.ask .canHandle m
    if can.r ≠ 0 then
      let (r, m) := checkTstate W m
      if r < 0 then (-1, m) else (0, m)
    else (0, m)

/-- signalmodule.c:471-540 -/
def signal (module : Obj) (signalnum : Int) (handler : Obj) (m : M S) : Obj × M S :=
  let m := W.act (.moduleState module) m
  let (can, m) := W.ask .canHandle m
  if can.r = 0 then W.fail "ValueError" "signal only works in main thread of the main interpreter" m
  else if signalnum < 1 ∨ signalnum ≥ 65 then W.fail "ValueError" "signal number out of range" m
  else
    let (callable, m) := W.ask (.callable handler) m
    let func : Option Act := if callable.r ≠ 0 then some .handler else if compareHandler W handler m.mign then some .ign else if compareHandler W handler m.mdfl then some .dfl else none
    match func with
    | none => W.fail "TypeError" "signal handler must be signal.SIG_IGN, signal.SIG_DFL, or a callable object" m
    | some func =>
      let (r, m) := checkTstate W m
      if r ≠ 0 then (0, m)
      else
        let (old, m) := W.ask (.setsig signalnum.toNat func) m
        if old.r = -1 then (0, W.act (.fromErrno m.errno) m)
        else
          let old_handler := getHandler signalnum.toNat m
          let m := setHandler signalnum.toNat handler (W.act (.incref handler) m)
          if old_handler ≠ 0 then (old_handler, m) else (NONE, m)
/-- signalmodule.c:559-575 -/
def getsignal (signalnum : Int) (m : M S) : Obj × M S :=
  if signalnum < 1 ∨ signalnum ≥ 65 then W.fail "ValueError" "signal number out of range" m
  else
    let old_handler := getHandler signalnum.toNat m
    if old_handler ≠ 0 then (old_handler, W.act (.incref old_handler) m) else (NONE, m)
/-- signalmodule.c:720-823 -/
def setWakeupFd (fdobj : Obj) (warn : Int) (m : M S) : Obj × M S :=
  let (fd, m) := W.ask (.asInt fdobj) m
  let fd := fd.r
  let (failed, m) := if fd = -1 then (let (e, m) := W.ask .occurred m; (decide (e.r ≠ 0), m)) else (false, m)
  if failed then (0, m)
  else
    let (can, m) := W.ask .canHandle m
    if can.r = 0 then W.fail "ValueError" "set_wakeup_fd only works in main thread of the main interpreter" m
    else
      let store (m : M S) : Obj × M S := let old := m.fd; W.obj (.long old) { m with fd := fd, warn := warn }
      if fd ≠ -1 then
        let (r, m) := W.ask (.fstat fd) m
        if r.r ≠ 0 then (0, m)
        else
          let (blocking, m) := W.ask (.blocking fd) m
          if blocking.r < 0 then (0, m)
          else if blocking.r ≠ 0 then W.fail "ValueError" s!"the fd {fd} must be in non-blocking mode" m
          else store m
      else store m
/-- signalmodule.c:827-837 -/
def capiSetWakeupFd (fd : Int) (m : M S) : Int × M S :=
  let fd := if fd < 0 then -1 else fd
  (m.fd, { m with fd := fd, warn := 1 })

/-- signalmodule.c:1902-1915 -/
def setInterruptEx (signum : Int) (m : M S) : Int × M S :=
  if signum < 1 ∨ signum ≥ 65 then (-1, m)
  else
    let func := getHandler signum.toNat m
    if !compareHandler W func m.ign && !compareHandler W func m.dfl then (0, tripSignal W signum.toNat m) else (0, m)
/-- signalmodule.c:1918-1921 -/
def setInterrupt (m : M S) : M S := (setInterruptEx W SIGINT m).2
/-- signalmodule.c:2010-2023 -/
def interruptOccurred (m : M S) : Int × M S :=
  let (can, m) := W.ask .canHandle m
  if can.r = 0 then (0, m) else if m.tripped SIGINT = 0 then (0, m) else (1, m.trip SIGINT 0)
/-- signalmodule.c:2028-2032 -/
def capiInterruptOccurred (m : M S) : Int × M S := interruptOccurred W m
/-- signalmodule.c:2037-2047 -/
def clearPending (m : M S) : M S := if m.isTripped = 0 then m else signals.foldl (fun m i => m.trip i 0) { m with isTripped := 0 }
/-- signalmodule.c:2050-2056 -/
def afterFork (m : M S) : M S := clearPending m
/-- signalmodule.c:2061-2065 -/
def isMainThread (m : M S) : Int × M S := let (a, m) := W.ask .canHandle m; (a.r, m)

/-- signalmodule.c:1924-1944 -/
def installHandlers (m : M S) : Int × M S :=
  let m := W.act (.setsig SIGPIPE .ign) m
  let m := W.act (.setsig SIGXFSZ .ign) m
  let (module, m) := W.obj (.import "_signal") m
  if module = 0 then (-1, m) else (0, W.act (.decref module) m)
/-- signalmodule.c:1956-1967 -/
def restoreSignals (m : M S) : M S := W.act (.setsig SIGXFSZ .dfl) (W.act (.setsig SIGPIPE .dfl) m)
/-- signalmodule.c:1971-2005 -/
def init (install : Int) (m : M S) : Int × M S :=
  let (d, m) := W.obj (.voidPtr 0) m
  let m := { m with dfl := d }
  if d = 0 then (-1, m)
  else
    let (i, m) := W.obj (.voidPtr 1) m
    let m := { m with ign := i }
    if i = 0 then (-1, m)
    else
      let m := signals.foldl (fun m i => m.trip i 0) m
      if install ≠ 0 then
        let (r, m) := installHandlers W m
        if r < 0 then (-1, m) else (0, m)
      else (0, m)
/-- Py_XDECREF() -/
def xdecref (o : Obj) (m : M S) : M S := if o = 0 then m else W.act (.decref o) m
/-- signalmodule.c:1736-1748: one turn -/
def finiOne (m : M S) (signum : Nat) : M S :=
  let func := getHandler signum m
  let m := setHandler signum 0 (m.trip signum 0)
  let m := if func ≠ 0 ∧ func ≠ NONE ∧ !compareHandler W func m.dfl ∧ !compareHandler W func m.ign then W.act (.setsig signum .dfl) m else m
  xdecref W func m
/-- signalmodule.c:1731-1759 -/
def fini (m : M S) : M S :=
  let m := signals.foldl (finiOne W) m
  let m := xdecref W m.dfl { m with dfl := 0 }
  xdecref W m.ign { m with ign := 0 }

/-- signalmodule.c:1404-1567, with the macros of glibc on x86-64 -/
def constants : List (String × Int) := [("NSIG", 65), ("SIG_BLOCK", 0), ("SIG_UNBLOCK", 1), ("SIG_SETMASK", 2), ("SIGHUP", 1), ("SIGINT", 2), ("SIGQUIT", 3), ("SIGILL", 4), ("SIGTRAP", 5), ("SIGIOT", 6), ("SIGABRT", 6), ("SIGFPE", 8), ("SIGKILL", 9), ("SIGBUS", 7), ("SIGSEGV", 11), ("SIGSYS", 31), ("SIGPIPE", 13), ("SIGALRM", 14), ("SIGTERM", 15), ("SIGUSR1", 10), ("SIGUSR2", 12), ("SIGCLD", 17), ("SIGCHLD", 17), ("SIGPWR", 30), ("SIGIO", 29), ("SIGURG", 23), ("SIGWINCH", 28), ("SIGPOLL", 29), ("SIGSTOP", 19), ("SIGTSTP", 20), ("SIGCONT", 18), ("SIGTTIN", 21), ("SIGTTOU", 22), ("SIGVTALRM", 26), ("SIGPROF", 27), ("SIGXCPU", 24), ("SIGXFSZ", 25), ("SIGRTMIN", 34), ("SIGRTMAX", 64), ("SIGSTKFLT", 16), ("ITIMER_REAL", 0), ("ITIMER_VIRTUAL", 1), ("ITIMER_PROF", 2)]
def addConstants (module : Obj) : List (String × Int) → M S → Int × M S
  | [], m => (0, m)
  | (name, v) :: l, m =>
    let (r, m) := W.ask (.intConst module name v) m
    if r.r < 0 then (-1, m) else addConstants module l m
/-- signalmodule.c:1574-1593: one turn; PyOS_getsig() answers 0 for SIG_DFL, 1 for SIG_IGN, and another number -/
def getSetOne (m : M S) (signum : Nat) : M S :=
  let (c_handler, m) := W.ask (.getsig signum) m
  let func := if c_handler.r = 0 then m.dfl else if c_handler.r = 1 then m.ign else NONE
  let old_func := getHandler signum m
  let m := setHandler signum func (W.act (.incref func) m)
  xdecref W old_func m
/-- signalmodule.c:1571-1607 -/
def getSetHandlers (dict : Obj) (m : M S) : Int × M S :=
  let m := signals.foldl (getSetOne W) m
  let sigint_func := getHandler SIGINT m
  if sigint_func = m.dfl then
    let (int_handler, m) := W.obj (.getItem dict "default_int_handler") m
    if int_handler = 0 then (-1, m)
    else
      let m := setHandler SIGINT int_handler m
      let m := W.act (.decref sigint_func) m
      (0, W.act (.setsig SIGINT .handler) m)
  else (0, m)
/-- signalmodule.c:1646-1669: the end of signal_module_exec() -/
def execTypes (module d : Obj) (m : M S) : Int × M S :=
  let (t, m) := W.obj (.newStructType "signal.struct_siginfo(si_signo si_code si_errno si_pid si_uid si_status si_band)7") m
  let m := { m with info := t }
  if t = 0 then (-1, m)
  else
    let (r, m) := W.ask (.addType module m.info) m
    if r.r < 0 then (-1, m)
    else
      let (main, m) := W.ask .mainInterp m
      if main.r ≠ 0 then
        let (r, m) := getSetHandlers W d m
        if r < 0 then (-1, m) else (0, m)
      else (0, m)
/-- signalmodule.c:1632-1643: the part before it -/
def execDict (module : Obj) (m : M S) : Int × M S :=
  let (d, m) := W.obj (.dict module) m
  let (r, m) := W.ask (.setItem d "SIG_DFL" m.dfl) m
  if r.r < 0 then (-1, m)
  else
    let (r, m) := W.ask (.setItem d "SIG_IGN" m.ign) m
    if r.r < 0 then (-1, m)
    else
      let (r, m) := W.ask (.setItem d "ItimerError" m.timer) m
      if r.r < 0 then (-1, m) else execTypes W module d m
/-- signalmodule.c:1611-1670 -/
def exec (module : Obj) (m : M S) : Int × M S :=
  let m := W.act (.moduleState module) m
  let m := { m with mdfl := m.dfl, mign := m.ign }
  let (e, m) := W.obj (.newException "signal.ItimerError") m
  let m := { m with timer := e }
  if e = 0 then (-1, m)
  else
    let (r, m) := addConstants W module constants m
    if r < 0 then (-1, m) else execDict W module m
/-- signalmodule.c:1684-1690 -/
def clear (module : Obj) (m : M S) : Int × M S :=
  let m := W.act (.moduleState module) m
  let m := xdecref W m.timer { m with timer := 0 }
  (0, xdecref W m.info { m with info := 0 })
/-- signalmodule.c:1693-1696 -/
def free (module : Obj) (m : M S) : M S := (clear W module m).2
/-- signalmodule.c:1724-1727 -/
def initModule (m : M S) : Obj × M S := W.obj (.defInit "_signal") m

/-- A siginfo_t, of glibc on x86-64: si_signo, si_errno, si_code, and si_pid, si_uid and si_status of a union, in which si_band is a long at the place of si_pid and si_uid -/
structure Info where
  signo : Int
  errno : Int
  code : Int
  pid : Int
  uid : Nat
  status : Int
  deriving DecidableEq, Repr
def Info.band (i : Info) : Int := let n := i.pid % 2 ^ 32 + 2 ^ 32 * (i.uid : Int); if n < 2 ^ 63 then n else n - 2 ^ 64
def Ans.info (a : Ans) : Info := ⟨a.a, a.b, a.c, a.d, a.e.toNat, a.f⟩
/-- signalmodule.c:1114-1145 -/
def fill (si : Info) (m : M S) : Obj × M S :=
  let (result, m) := W.obj (.structNew m.info) m
  if result = 0 then (0, m)
  else
    let item (i : Nat) (c : Call) (m : M S) : M S := let (v, m) := W.obj c m; W.act (.slot result i v) m
    let m := item 0 (.long si.signo) m
    let m := item 1 (.long si.code) m
    let m := item 2 (.long si.errno) m
    let m := item 3 (.long si.pid) m
    let m := item 4 (.uid si.uid) m
    let m := item 5 (.long si.status) m
    let m := item 6 (.long si.band) m
    let (e, m) := W.ask .occurred m
    if e.r ≠ 0 then (0, W.act (.decref result) m) else (result, m)
/-- signalmodule.c:1171-1182: one turn; the result has err, async_err and si -/
def waitinfoTurn (mask : Nat) (m : M S) : M S ⊕ (Int × Int × Info) × M S :=
  let m := W.act .detach m
  let (err, m) := W.ask (.sigwaitinfo mask) m
  let m := W.act .attach m
  if err.r = -1 ∧ m.errno = EINTR then
    let (async_err, m) := checkSignals W m
    if async_err = 0 then .inl m else .inr ((-1, async_err, err.info), m)
  else .inr ((err.r, 0, err.info), m)
/-- signalmodule.c:1163-1187 -/
def sigwaitinfo (fuel : Nat) (module : Obj) (mask : Nat) (m : M S) : Option (Obj × M S) :=
  (turns (waitinfoTurn W mask) fuel m).map fun ((err, async_err, si), m) =>
    if err = -1 then (if async_err = 0 then (0, W.act (.fromErrno m.errno) m) else (0, m))
    else fill W si (W.act (.moduleState module) m)
/-- signalmodule.c:1224-1252: one turn, with timeout; the result is an object, or si for fill_siginfo() -/
def timedwaitTurn (mask : Nat) (deadline : Int) (p : Int × M S) : (Int × M S) ⊕ (Obj ⊕ Info) × M S :=
  let (timeout, m) := p
  let (ts, m) := W.ask (.asTimespec timeout) m
  if ts.r < 0 then .inr (.inl 0, m)
  else
    let m := W.act .detach m
    let (res, m) := W.ask (.sigtimedwait mask ts.a ts.b) m
    let m := W.act .attach m
    if res.r ≠ -1 then .inr (.inr res.info, m)
    else if m.errno ≠ EINTR then
      if m.errno = EAGAIN then .inr (.inl NONE, m) else .inr (.inl 0, W.act (.fromErrno m.errno) m)
    else
      let (e, m) := checkSignals W m
      if e ≠ 0 then .inr (.inl 0, m)
      else
        let (t, m) := W.ask (.deadlineGet deadline) m
        if t.a < 0 then .inr (.inr res.info, m) else .inl (t.a, m)
/-- signalmodule.c:1206-1256 -/
def sigtimedwait (fuel : Nat) (module : Obj) (mask : Nat) (timeout_obj : Obj) (m : M S) : Option (Obj × M S) :=
  let (t, m) := W.ask (.fromSeconds timeout_obj 1) m
  if t.r < 0 then some (0, m)
  else if t.a < 0 then some (W.fail "ValueError" "timeout must be non-negative" m)
  else
    let (deadline, m) := W.ask (.deadlineInit t.a) m
    (turns (timedwaitTurn W mask deadline.a) fuel (t.a, m)).map fun (r, m) =>
      match r with
      | .inl o => (o, m)
      | .inr si => fill W si (W.act (.moduleState module) m)

/-- posixmodule.c:1762-1786: one turn with the mask; the result is the mask, or none for `goto error`, before the iterator is given back -/
def converterTurn (iterator : Obj) (p : Nat × M S) : (Nat × M S) ⊕ Option Nat × M S :=
  let (mask, m) := p
  let (item, m) := W.obj (.next iterator) m
  if item = 0 then .inr (some mask, m)
  else
    let (signum, m) := W.ask (.asLong item) m
    let m := W.act (.decref item) m
    if signum.a ≤ 0 ∨ signum.a ≥ 65 then
      let (say, m) := if signum.b ≠ 0 ∨ signum.a ≠ -1 then (true, m) else (let (e, m) := W.ask .occurred m; (decide (e.r = 0), m))
      .inr (none, if say then W.act (.raise "ValueError" s!"signal number {signum.a} out of range [1; 64]") m else m)
    else
      let (r, m) := W.ask (.addSig signum.a) m
      if r.r = 0 then .inl (mask ||| 2 ^ (signum.a.toNat - 1), m)
      else if m.errno ≠ EINVAL then .inr (none, W.act (.fromErrno m.errno) m)
      else
        let (w, m) := W.ask (.warn s!"invalid signal number {signum.a}, please use valid_signals()") m
        if w.r ≠ 0 then .inr (none, m) else .inl (mask, m)
/-- posixmodule.c:1739-1793: the mask, or none for 0 -/
def sigsetConverter (fuel : Nat) (obj : Obj) (m : M S) : Option (Option Nat × M S) :=
  let (r, m) := W.ask .emptyset m
  if r.r < 0 then some (none, W.act (.fromErrno m.errno) m)
  else
    let (iterator, m) := W.obj (.iter obj) m
    if iterator = 0 then some (none, m)
    else (turns (converterTurn W iterator) fuel (0, m)).map fun (mask, m) =>
      match mask with
      | none => (none, W.act (.decref iterator) m)
      | some mask =>
        let (e, m) := W.ask .occurred m
        (if e.r = 0 then some mask else none, W.act (.decref iterator) m)

end PyLean.CoreLibs.Sgh
