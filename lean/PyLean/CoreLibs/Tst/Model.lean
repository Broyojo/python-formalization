import PyLean.CoreLibs.Thn.Laws
import PyLean.CoreLibs.Ptm.Model
import PyLean.CoreLibs.Thr.Model

/-!
The start and the end of threads, the names of threads and the module _thread itself, of Modules/_threadmodule.c of CPython 3.15.2, in a build with the GIL for 64-bit Linux.

The functions of a thread handle that they call are the mirrored ones of CoreLibs/Thn, in the same state. Each other call out of these functions is a `Call` with its arguments, and the world says what it answers, a number, and can change all of the state. Objects are numbers: 0 is NULL, 1 is None, 3 is RuntimeError.
-/

namespace PyLean.CoreLibs.Tst
open Thn (Mem Handle)
open PyLean.Binary64 (F64)

abbrev Obj := Nat
def NONE : Obj := 1
def RUNTIME_ERROR : Obj := 3

/-- struct bootstate, but for its handle, which is the one of the state, and its event handle_ready -/
structure Boot where
  ts : Nat
  func : Obj
  args : Obj
  kwargs : Obj
  deriving DecidableEq

inductive Call where
  /-- A call of a function of CoreLibs/Thn, or one of the same calls here: PyErr_SetString(), PyErr_NoMemory(), PyThread_get_thread_ident_ex(), the mutexes, PyLong_FromUnsignedLongLong() -/
  | handle (c : Thn.Call)
  | incref (o : Obj) | decref (o : Obj)
  /-- PyMem_RawMalloc() and PyMem_RawFree() of a struct bootstate -/
  | mallocBoot | freeBoot
  /-- PyEvent_Wait() and _PyEvent_Notify() of boot->handle_ready -/
  | waitReady | ready
  /-- _PyThreadState_MustExit(), _PyThreadState_Bind(), PyEval_AcquireThread(), PyThreadState_Clear(), PyThreadState_Delete(), _PyThreadState_DeleteCurrent() -/
  | mustExit (ts : Nat) | bind (ts : Nat) | acquire (ts : Nat) | clearThread (ts : Nat) | deleteThread (ts : Nat) | deleteCurrent (ts : Nat)
  /-- _Py_atomic_add_ssize(&tstate->interp->threads.count, n) -/
  | count (n : Int)
  /-- PyObject_Call(func, args, kwargs) -/
  | call (func args kwargs : Obj)
  /-- PyErr_ExceptionMatches(PyExc_<cls>), PyErr_Clear(), PyErr_FormatUnraisable(format, o), PyErr_Occurred() -/
  | matches (cls : String) | clear | unraisable (format : String) (o : Obj) | occurred
  /-- _PyThreadState_New(interp, whence) -/
  | newThread (whence : Int)
  /-- _PyInterpreterState_GetFinalizing(interp) -/
  | interpFinalizing
  | moduleState (module : Obj)
  | callable (o : Obj) | isTuple (o : Obj) | isDict (o : Obj) | isInt (o : Obj)
  /-- Py_IS_TYPE(o, state->thread_handle_type) -/
  | isHandle (o : Obj)
  /-- PySys_Audit(event, format, ...) -/
  | audit (event format : String) (args : List Int)
  /-- PyTuple_New(0) -/
  | emptyTuple
  /-- PyLong_AsUnsignedLongLong() -/
  | asULL (o : Obj)
  /-- PyErr_SetFromErrno(PyExc_OSError) with this errno -/
  | fromErrno (e : Int)
  /-- PyUnicode_DecodeFSDefault() -/
  | decodeFs (bytes : List Nat)
  /-- PyBytes_FromStringAndSize() -/
  | newBytes (bytes : List Nat)
  /-- pthread_setname_np(pthread_self(), name) -/
  | setName (name : List Nat)
  /-- For one handle of several: ThreadHandle_ident(), ThreadHandle_incref(), ThreadHandle_join(i, ns), ThreadHandle_decref() -/
  | identOf (i : Nat) | increfOf (i : Nat) | joinOf (i : Nat) (ns : Int) | decrefOf (i : Nat)
  /-- PyModule_GetDict(), PyThread_init_thread(), PyType_FromSpec(), PyType_FromModuleAndSpec(module, spec, NULL), a spec by its name -/
  | getDict (module : Obj) | initThread | typeFromSpec (name : String) | typeFromModule (module : Obj) (name : String)
  /-- PyDict_SetItemString(), PyModule_AddType(), PyStructSequence_NewType(), PyFloat_FromDouble(), PyModule_Add(), PyModule_AddIntConstant() -/
  | dictSet (d : Obj) (name : String) (o : Obj) | addType (module o : Obj) | newStruct (name : String) | float (x : F64) | add (module : Obj) (name : String) (o : Obj) | addInt (module : Obj) (name : String) (n : Int)
  /-- PyModuleDef_Init(), a definition by its m_name -/
  | moduleDef (name : String)
  deriving DecidableEq

structure World (S : Type) where
  int : Call → Mem S → Int × Mem S
  /-- PyThread_start_joinable_thread(thread_run, boot, &ident, &os_handle): the result and the two -/
  start : Boot → Mem S → (Int × Nat × Nat) × Mem S
  /-- PyArg_ParseTupleAndKeywords(args, kwargs, "O|Op:start_joinable_thread", {"function", "handle", "daemon"}, ...): `none` for an exception, and the two that can be left out -/
  parse : Mem S → Option (Obj × Option Obj × Option Int) × Mem S
  /-- pthread_getname_np(pthread_self(), name, 100): the result and the bytes up to the first NUL -/
  getName : Mem S → (Int × List Nat) × Mem S
  /-- PyUnicode_AsEncodedString(o, encoding, errors): the object and its bytes -/
  encode : Obj → String → String → Mem S → Option (Obj × List Nat) × Mem S
  /-- interp->feature_flags and interp->unicode.fs_codec.encoding -/
  flags : Mem S → Nat
  encoding : Mem S → String

variable {S : Type} (W : World S)
def World.act (c : Call) (m : Mem S) : Mem S := (W.int c m).2
/-- The same world for the functions of CoreLibs/Thn; those that are used here convert no time. -/
def World.thn : Thn.World S := ⟨fun c m => W.int (.handle c) m, fun _ m => ((0, 0), m)⟩
def World.raise (cls text : String) (m : Mem S) : Mem S := W.act (.handle (.raise cls text)) m

/-- _threadmodule.c:344-353 -/
def bootFree (b : Boot) (me : Nat) (decref : Int) (m : Mem S) : Mem S :=
  let m :=
    if decref ≠ 0 then
      let m := W.act (.decref b.func) m
      let m := W.act (.decref b.args) m
      if b.kwargs ≠ 0 then W.act (.decref b.kwargs) m else m
    else m
  let m := Thn.decref W.thn me m
  W.act .freeBoot m
/-- _threadmodule.c:410-413 -/
def runExit (me : Nat) (m : Mem S) : Mem S :=
  let m := Thn.removeShutdown W.thn me m
  let m := Thn.notify W.thn m
  Thn.decref W.thn me m
/-- _threadmodule.c:356-419 -/
def threadRun (b : Boot) (me : Nat) (m : Mem S) : Mem S :=
  let tstate := b.ts
  let m := W.act .waitReady m
  let m := Thn.incref m
  let (exit, m) := W.int (.mustExit tstate) m
  if exit ≠ 0 then
    let m := bootFree W b me 0 m
    runExit W me m
  else
    let m := W.act (.bind tstate) m
    let m := W.act (.acquire tstate) m
    let m := W.act (.count 1) m
    let (res, m) := W.int (.call b.func b.args b.kwargs) m
    let m :=
      if res = 0 then
        let (isExit, m) := W.int (.matches "SystemExit") m
        if isExit ≠ 0 then W.act .clear m
        else W.act (.unraisable "Exception ignored in thread started by %R" b.func) m
      else W.act (.decref res.toNat) m
    let m := bootFree W b me 1 m
    let m := W.act (.count (-1)) m
    let m := W.act (.clearThread tstate) m
    let m := W.act (.deleteCurrent tstate) m
    runExit W me m
/-- _threadmodule.c:422-429 -/
def forceDone (m : Mem S) : Int × Mem S :=
  let m := Thn.notify W.thn m
  (0, Thn.setState W.thn Thn.DONE m)
/-- _threadmodule.c:497-499: start_failed -/
def startFailed (m : Mem S) : Int × Mem S := (-1, (Thn.callOnce W.thn (forceDone W) m).2)
/-- _PyThreadState_WHENCE_THREADING and _PyThreadState_WHENCE_THREADING_DAEMON, Include/cpython/pystate.h:107-110 -/
def THREADING : Int := 3
def THREADING_DAEMON : Int := 6
/-- _threadmodule.c:432-500 -/
def handleStart (func args kwargs : Obj) (daemon : Int) (me : Nat) (m : Mem S) : Int × Mem S :=
  let m := W.act (.handle .lock) m
  if m.h.state ≠ Thn.NOT_STARTED then
    let m := W.act (.handle .unlock) m
    (-1, W.raise "RuntimeError" "thread already started" m)
  else
    let m := { m with h := { m.h with state := Thn.STARTING } }
    let m := W.act (.handle .unlock) m
    let (boot, m) := W.int .mallocBoot m
    if boot = 0 then startFailed W (W.act (.handle .noMemory) m)
    else
      let whence := if daemon ≠ 0 then THREADING_DAEMON else THREADING
      let (ts, m) := W.int (.newThread whence) m
      if ts = 0 then
        let m := W.act .freeBoot m
        let (e, m) := W.int .occurred m
        let m := if e = 0 then W.act (.handle .noMemory) m else m
        startFailed W m
      else
        let m := W.act (.incref func) m
        let m := W.act (.incref args) m
        let m := if kwargs ≠ 0 then W.act (.incref kwargs) m else m
        let b : Boot := ⟨ts.toNat, func, args, kwargs⟩
        let m := Thn.incref m
        let ((r, ident, os), m) := W.start b m
        if r ≠ 0 then
          let m := W.act (.clearThread b.ts) m
          let m := W.act (.deleteThread b.ts) m
          let m := bootFree W b me 1 m
          startFailed W (W.raise "RuntimeError" "can't start new thread" m)
        else
          let m := W.act (.handle .lock) m
          let m := { m with h := { m.h with ident := ident } }
          let m := { m with h := { m.h with hasOs := true } }
          let m := { m with h := { m.h with os := os } }
          let m := { m with h := { m.h with state := Thn.RUNNING } }
          let m := W.act (.handle .unlock) m
          (0, W.act .ready m)
/-- _threadmodule.c:1902-1932; Py_RTFLAGS_THREADS is 1UL << 10 -/
def doStart (func args kwargs : Obj) (daemon : Int) (me : Nat) (m : Mem S) : Int × Mem S :=
  if W.flags m &&& (1 <<< 10) = 0 then (-1, W.raise "RuntimeError" "thread is not supported for isolated subinterpreters" m)
  else
    let (f, m) := W.int .interpFinalizing m
    if f ≠ 0 then (-1, W.raise "PythonFinalizationError" "can't create new thread at interpreter shutdown" m)
    else
      let m := if daemon = 0 then Thn.addShutdown W.thn me m else m
      let (r, m) := handleStart W func args kwargs daemon me m
      if r < 0 then
        let m := if daemon = 0 then Thn.removeShutdown W.thn me m else m
        (-1, m)
      else (0, m)
/-- PyArg_UnpackTuple(), by _PyArg_CheckPositional(), Python/getargs.c:2836-2877: the text of its TypeError -/
def checkPositional (name : String) (nargs min max : Nat) : Option String :=
  let text (q : String) (n : Nat) := s!"{name} expected {if min = max then "" else q}{n} argument{if n = 1 then "" else "s"}, got {nargs}"
  if nargs < min then some (text "at least " min)
  else if nargs = 0 then none
  else if nargs > max then some (text "at most " max)
  else none
/-- _threadmodule.c:1935-1978 -/
def startNew (module : Obj) (fargs : List Obj) (me : Nat) (m : Mem S) : Int × Mem S :=
  let m := W.act (.moduleState module) m
  match checkPositional "start_new_thread" fargs.length 2 3 with
  | some t => (0, W.raise "TypeError" t m)
  | none =>
    let func := fargs.getD 0 0
    let args := fargs.getD 1 0
    let kwargs := fargs.getD 2 0
    let (c, m) := W.int (.callable func) m
    if c = 0 then (0, W.raise "TypeError" "first arg must be callable" m)
    else
      let (c, m) := W.int (.isTuple args) m
      if c = 0 then (0, W.raise "TypeError" "2nd arg must be a tuple" m)
      else
        let (c, m) := if kwargs ≠ 0 then W.int (.isDict kwargs) m else (1, m)
        if c = 0 then (0, W.raise "TypeError" "optional 3rd arg must be a dictionary" m)
        else
          let (r, m) := W.int (.audit "_thread.start_new_thread" "OOO" [func, args, if kwargs ≠ 0 then kwargs else NONE]) m
          if r < 0 then (0, m)
          else
            let (handle, m) := Thn.new W.thn me m
            if !handle then (0, m)
            else
              let (st, m) := doStart W func args kwargs 1 me m
              if st < 0 then (0, Thn.decref W.thn me m)
              else
                let (ident, m) := Thn.getIdent W.thn m
                let m := Thn.decref W.thn me m
                W.int (.handle (.ofNat ident)) m
/-- _threadmodule.c:2037-2054 -/
def joinableWith (func hobj : Obj) (daemon : Int) (me : Nat) (m : Mem S) : Int × Mem S :=
  let (args, m) := W.int .emptyTuple m
  if args = 0 then (0, m)
  else
    let (st, m) := doStart W func args.toNat 0 daemon me m
    let m := W.act (.decref args.toNat) m
    if st < 0 then (0, W.act (.decref hobj) m)
    else (hobj, m)
/-- _threadmodule.c:2000-2055 -/
def startJoinable (module : Obj) (me : Nat) (m : Mem S) : Int × Mem S :=
  let m := W.act (.moduleState module) m
  match W.parse m with
  | (none, m) => (0, m)
  | (some (func, hobj, daemon), m) =>
    let daemon := daemon.getD 1
    let (c, m) := W.int (.callable func) m
    if c = 0 then (0, W.raise "TypeError" "thread function must be callable" m)
    else
      let (bad, hobj, m) : Bool × Obj × Mem S := match hobj with
        | none => (false, NONE, m)
        | some hobj =>
          if hobj ≠ NONE then (let (t, m) := W.int (.isHandle hobj) m; (decide (t = 0), hobj, m)) else (false, hobj, m)
      if bad then (0, W.raise "TypeError" "'handle' must be a _ThreadHandle" m)
      else
        let (r, m) := W.int (.audit "_thread.start_joinable_thread" "OiO" [func, daemon, hobj]) m
        if r < 0 then (0, m)
        else if hobj = NONE then
          let (hobj, m) := Thn.objNew W.thn me m
          if hobj = 0 then (0, m) else joinableWith W func hobj.toNat daemon me m
        else
          let m := W.act (.incref hobj) m
          joinableWith W func hobj daemon me m
/-- _threadmodule.c:2454-2475 -/
def makeHandle (module identobj : Obj) (me : Nat) (m : Mem S) : Int × Mem S :=
  let m := W.act (.moduleState module) m
  let (c, m) := W.int (.isInt identobj) m
  if c = 0 then (0, W.raise "TypeError" "ident must be an integer" m)
  else
    let (ident, m) := W.int (.asULL identobj) m
    let (e, m) := W.int .occurred m
    if e ≠ 0 then (0, m)
    else
      let (hobj, m) := Thn.objNew W.thn me m
      if hobj = 0 then (0, m)
      else
        let m := W.act (.handle .lock) m
        let m := { m with h := { m.h with ident := ident.toNat } }
        let m := { m with h := { m.h with state := Thn.RUNNING } }
        (hobj, W.act (.handle .unlock) m)
/-- _threadmodule.c:2514-2554 -/
def getName (m : Mem S) : Int × Mem S :=
  let ((rc, name), m) := W.getName m
  if rc ≠ 0 then W.int (.fromErrno rc) m
  else W.int (.decodeFs name) m
/-- _PYTHREAD_NAME_MAXLEN on Linux, configure.ac:8080 -/
def NAME_MAXLEN : Nat := 15
/-- _threadmodule.c:2605-2626: pthread_setname_np() reads the name up to the first NUL -/
def setNameTo (encoded : Obj) (bytes : List Nat) (m : Mem S) : Int × Mem S :=
  let (rc, m) := W.int (.setName (bytes.takeWhile (· ≠ 0))) m
  let m := W.act (.decref encoded) m
  if rc ≠ 0 then W.int (.fromErrno rc) m else (NONE, m)
/-- _threadmodule.c:2568-2651 -/
def setName (o : Obj) (m : Mem S) : Int × Mem S :=
  let encoding := W.encoding m
  match W.encode o encoding "replace" m with
  | (none, m) => (0, m)
  | (some (encoded, bytes), m) =>
    if bytes.length > NAME_MAXLEN then
      let cut := bytes.take NAME_MAXLEN
      let (truncated, m) := W.int (.newBytes cut) m
      if truncated = 0 then (0, W.act (.decref encoded) m)
      else
        let m := W.act (.decref encoded) m
        setNameTo W truncated.toNat cut m
    else setNameTo W encoded bytes m

/-- The loop of _threadmodule.c:2416-2424 over the handles for the shutdown -/
def findOther (ident : Int) : List Nat → Mem S → Option Nat × Mem S
  | [], m => (none, m)
  | cur :: l, m =>
    let (i, m) := W.int (.identOf cur) m
    if i ≠ ident then (some cur, W.act (.increfOf cur) m) else findOther ident l m
/-- The loop of _threadmodule.c:2413-2442; `none` without fuel -/
def shutdownLoop (ident : Int) : Nat → Mem S → Option (Int × Mem S)
  | 0, _ => none
  | n + 1, m =>
    let m := W.act (.handle .headLock) m
    let (handle, m) := findOther W ident m.shutdown m
    let m := W.act (.handle .headUnlock) m
    match handle with
    | none => some (NONE, m)
    | some h =>
      let (r, m) := W.int (.joinOf h (-1)) m
      if r < 0 then some (0, W.act (.decrefOf h) m)
      else shutdownLoop ident n (W.act (.decrefOf h) m)
/-- _threadmodule.c:2408-2445 -/
def shutdown (fuel : Nat) (module : Obj) (m : Mem S) : Option (Int × Mem S) :=
  let (ident, m) := W.int (.handle .myIdent) m
  let m := W.act (.moduleState module) m
  shutdownLoop W ident fuel m

/-! The module. -/
/-- The types of thread_module_state -/
structure Types where
  excepthook : Obj
  lock : Obj
  rlock : Obj
  local_ : Obj
  localDummy : Obj
  threadHandle : Obj
  deriving DecidableEq
structure St (S : Type) where
  t : Types
  rest : S
  deriving DecidableEq
def setT (f : Types → Types) (m : Mem (St S)) : Mem (St S) := { m with rest := { m.rest with t := f m.rest.t } }
variable (V : World (St S))

/-- Steps that end with the first answer below 0 -/
abbrev Step (S : Type) := Mem (St S) → Option Unit × Mem (St S)
def seq : List (Step S) → Mem (St S) → Int × Mem (St S)
  | [], m => (0, m)
  | f :: l, m => match f m with | (none, m) => (-1, m) | (some _, m) => seq l m
/-- if (f(...) < 0) { return -1; } -/
def try_ (c : Types → Call) : Step S := fun m =>
  let (r, m) := V.int (c m.rest.t) m
  if r < 0 then (none, m) else (some (), m)
/-- state->f = f(...); if (state->f == NULL) { return -1; } -/
def make (c : Call) (set : Obj → Types → Types) : Step S := fun m =>
  let (o, m) := V.int c m
  let m := setT (set o.toNat) m
  if o = 0 then (none, m) else (some (), m)
/-- (double)PY_TIMEOUT_MAX * 1e-6, the smaller one of it and PyTime_AsSecondsDouble(PyTime_MAX), rounded down -/
def timeoutMax : F64 :=
  let timeout := F64.mul (F64.ofInt Thr.TIMEOUT_MAX) (F64.ofRat (1 / 1000000))
  let time := Ptm.asSecondsDouble_ 9223372036854775807
  let timeout := if F64.lt time timeout then time else timeout
  F64.floor timeout
/-- _threadmodule.c:2703-2818 -/
def exec (module : Obj) (m : Mem (St S)) : Int × Mem (St S) :=
  let m := V.act (.moduleState module) m
  let (d, m) := V.int (.getDict module) m
  let d := d.toNat
  let m := V.act .initThread m
  seq [
    make V (.typeFromSpec "_thread._ThreadHandle") fun o t => { t with threadHandle := o },
    try_ V fun t => .dictSet d "_ThreadHandle" t.threadHandle,
    make V (.typeFromModule module "_thread.lock") fun o t => { t with lock := o },
    try_ V fun t => .addType module t.lock,
    try_ V fun t => .dictSet d "LockType" t.lock,
    make V (.typeFromModule module "_thread.RLock") fun o t => { t with rlock := o },
    try_ V fun t => .addType module t.rlock,
    make V (.typeFromSpec "_thread._localdummy") fun o t => { t with localDummy := o },
    make V (.typeFromModule module "_thread._local") fun o t => { t with local_ := o },
    try_ V fun t => .addType module t.local_,
    try_ V fun _ => .dictSet d "error" RUNTIME_ERROR,
    make V (.newStruct "_thread._ExceptHookArgs") fun o t => { t with excepthook := o },
    try_ V fun t => .addType module t.excepthook,
    fun m =>
      let (f, m) := V.int (.float timeoutMax) m
      try_ V (fun _ => .add module "TIMEOUT_MAX" f.toNat) m,
    fun m => (some (), { m with shutdown := [] }),
    try_ V fun _ => .addInt module "_NAME_MAXLEN" NAME_MAXLEN] m
/-- Py_CLEAR() of a field of the state -/
def clearOne (get : Types → Obj) (zero : Types → Types) (m : Mem (St S)) : Mem (St S) :=
  let o := get m.rest.t
  if o ≠ 0 then V.act (.decref o) (setT zero m) else m
/-- _threadmodule.c:2835-2849 -/
def clear (module : Obj) (m : Mem (St S)) : Int × Mem (St S) :=
  let m := V.act (.moduleState module) m
  let m := clearOne V (·.excepthook) (fun t => { t with excepthook := 0 }) m
  let m := clearOne V (·.lock) (fun t => { t with lock := 0 }) m
  let m := clearOne V (·.rlock) (fun t => { t with rlock := 0 }) m
  let m := clearOne V (·.local_) (fun t => { t with local_ := 0 }) m
  let m := clearOne V (·.localDummy) (fun t => { t with localDummy := 0 }) m
  let m := clearOne V (·.threadHandle) (fun t => { t with threadHandle := 0 }) m
  (0, Thn.clearShutdown V.thn m)
/-- _threadmodule.c:2852-2855 -/
def free (module : Obj) (m : Mem (St S)) : Mem (St S) := (clear V module m).2
/-- _threadmodule.c:2884-2887 -/
def init (m : Mem S) : Int × Mem S := W.int (.moduleDef "_thread") m

end PyLean.CoreLibs.Tst
