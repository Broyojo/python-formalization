/-!
Small functions of the module _thread, and its excepthook, of Modules/_threadmodule.c of CPython 3.15.2 for 64-bit Linux, in a build with the GIL.

Each call out of these functions is a `Call` with its arguments, and the world says what it answers; it can change the rest of the state, of which nothing is known here. Objects are numbers: 0 is NULL, 1 is None, 2 is SystemExit.
-/

namespace PyLean.CoreLibs.Tmf

abbrev Obj := Nat
def NONE : Obj := 1
def SYSTEM_EXIT : Obj := 2

inductive Call where
  /-- PyArg_ParseTuple(args, format, &n) for one optional int -/
  | parse (format : String)
  /-- PyErr_SetString() -/
  | raise (cls text : String)
  /-- PyErr_SetNone() -/
  | raiseNone (cls : String)
  /-- PyErr_SetInterruptEx() -/
  | interrupt (signum : Int)
  /-- _PyModule_GetState(module), and PyType_GetModuleByDef(cls, &thread_module) -/
  | moduleState (module : Obj)
  | moduleOf (cls : Obj)
  /-- lock_new_impl(state->lock_type) -/
  | newLock (state : Obj)
  | myIdent | nativeId
  | ofNat (n : Nat)
  | ofInt (n : Int)
  | getStack
  | setStack (n : Int)
  /-- PyFile_WriteString(text, file), PyFile_WriteObject(o, file, Py_PRINT_RAW) -/
  | writeText (text : String) (file : Obj)
  | writeStr (o file : Obj)
  /-- PyObject_GetOptionalAttr(o, name, &r): -1, 0 or 1, and the object -/
  | optionalAttr (o : Obj) (name : String)
  /-- PyObject_GetAttrString(o, name) -/
  | attr (o : Obj) (name : String)
  /-- PyUnicode_FromFormat("%llu", n) -/
  | format (n : Nat)
  | clear
  /-- _PyErr_Display(file, type, value, traceback) -/
  | display (file type value tb : Obj)
  | flush (file : Obj)
  /-- PySys_GetOptionalAttr("stderr", &file) -/
  | stderr
  deriving DecidableEq

structure World (S : Type) where
  int : Call → S → Int × S
  obj : Call → S → Obj × S
  /-- `none` for an exception, `some none` when the argument is left out -/
  parse : Call → S → Option (Option Int) × S
  find : Call → S → (Int × Obj) × S
  act : Call → S → S
  /-- The interpreter: feature_flags, threads.count, whether it is the main one, and _PyRuntime.main_thread -/
  flags : S → Nat
  count : S → Int
  main : S → Bool
  mainThread : S → Nat

variable {S : Type} (W : World S)

/-- _threadmodule.c:57-62 -/
def getState (module : Obj) (s : S) : Obj × S := W.obj (.moduleState module) s
/-- _threadmodule.c:65-73 -/
def getStateByCls (cls : Obj) (s : S) : Obj × S :=
  let (module, s) := W.obj (.moduleOf cls) s
  if module = 0 then (0, s) else getState W module s
/-- _threadmodule.c:1883-1892; Py_RTFLAGS_DAEMON_THREADS is 1UL << 11 -/
def daemonAllowed (s : S) : Bool × S := if W.flags s &&& (1 <<< 11) ≠ 0 then (true, s) else (false, s)
/-- _threadmodule.c:2072-2076 -/
def exitThread (s : S) : Obj × S := (0, W.act (.raiseNone "SystemExit") s)
/-- _threadmodule.c:2092-2104; SIGINT is 2 -/
def interruptMain (s : S) : Obj × S :=
  match W.parse (.parse "|i:signum") s with
  | (none, s) => (0, s)
  | (some signum, s) =>
    let (r, s) := W.int (.interrupt (signum.getD 2)) s
    if r ≠ 0 then (0, W.act (.raise "ValueError" "signal number out of range") s) else (NONE, s)
/-- _threadmodule.c:2119-2123 -/
def allocateLock (module : Obj) (s : S) : Obj × S :=
  let (state, s) := getState W module s
  W.obj (.newLock state) s
/-- PYTHREAD_INVALID_THREAD_ID, (unsigned long)-1 -/
def INVALID : Nat := 18446744073709551615
/-- _threadmodule.c:2139-2147 -/
def getIdent (s : S) : Obj × S :=
  let (ident, s) := W.obj .myIdent s
  if ident = INVALID then (0, W.act (.raise "RuntimeError" "no current thread ident") s)
  else W.obj (.ofNat ident) s
/-- _threadmodule.c:2163-2167 -/
def getNativeId (s : S) : Obj × S :=
  let (id, s) := W.obj .nativeId s
  W.obj (.ofNat id) s
/-- _threadmodule.c:2179-2183 -/
def countThreads (s : S) : Obj × S := W.obj (.ofInt (W.count s)) s
/-- _PyOS_MIN_STACK_SIZE + SYSTEM_PAGE_SIZE: Include/internal/pycore_pythonrun.h:40-68 and pycore_obmalloc.h:176 -/
def MIN_SIZE : Int := 3 * 2 ^ 14 + 4 * 1024
/-- _threadmodule.c:2198-2230 -/
def stackSize (s : S) : Obj × S :=
  match W.parse (.parse "|n:stack_size") s with
  | (none, s) => (0, s)
  | (some size, s) =>
    let size := size.getD 0
    if size ≠ 0 ∧ size < MIN_SIZE then (0, W.act (.raise "ValueError" s!"size must be at least {MIN_SIZE} bytes") s)
    else
      let (old, s) := W.int .getStack s
      let (rc, s) := W.int (.setStack size) s
      if rc = -1 then (0, W.act (.raise "ValueError" s!"size not valid: {size} bytes") s)
      else if rc = -2 then (0, W.act (.raise "RuntimeError" "setting stack size not supported") s)
      else W.obj (.ofInt old) s
/-- _threadmodule.c:2395-2399 -/
def isMain (s : S) : Bool × S := (W.main s, s)
/-- _threadmodule.c:2485-2488 -/
def mainIdent (s : S) : Obj × S := W.obj (.ofNat (W.mainThread s)) s

/-- _threadmodule.c:2275-2294: the name of a thread without one; below 0 for an exception -/
def writeIdent (file : Obj) (s : S) : Int × S :=
  let (ident, s) := W.obj .myIdent s
  let (str, s) := W.obj (.format ident) s
  if str ≠ 0 then
    let (r, s) := W.int (.writeStr str file) s
    if r < 0 then (-1, s) else (0, s)
  else
    let s := W.act .clear s
    let (r, s) := W.int (.writeText "<failed to get thread name>" file) s
    if r < 0 then (-1, s) else (0, s)
/-- _threadmodule.c:2296-2307 -/
def writeRest (file type value tb : Obj) (s : S) : Int × S :=
  let (r, s) := W.int (.writeText ":\n" file) s
  if r < 0 then (-1, s)
  else
    let s := W.act (.display file type value tb) s
    let (r, s) := W.int (.flush file) s
    if r < 0 then (-1, s) else (0, s)
/-- _threadmodule.c:2254-2307 -/
def hookFile (file type value tb thread : Obj) (s : S) : Int × S :=
  let (r, s) := W.int (.writeText "Exception in thread " file) s
  if r < 0 then (-1, s)
  else
    let ((r, name), s) := if thread ≠ NONE then W.find (.optionalAttr thread "name") s else ((0, 0), s)
    if r < 0 then (-1, s)
    else
      let (r, s) :=
        if name ≠ 0 then (let (r, s) := W.int (.writeStr name file) s; if r < 0 then (-1, s) else (0, s))
        else writeIdent W file s
      if r < 0 then (-1, s) else writeRest W file type value tb s
/-- _threadmodule.c:2361-2385: the last part, with a file -/
def hookWith (file type value tb thread : Obj) (s : S) : Obj × S :=
  let (r, s) := hookFile W file type value tb thread s
  if r < 0 then (0, s) else (NONE, s)
/-- _threadmodule.c:2332-2386: `right` when the type of the argument is state->excepthook_type, whose items are the other four -/
def excepthook (right : Bool) (type value tb thread : Obj) (s : S) : Obj × S :=
  if !right then (0, W.act (.raise "TypeError" "_thread.excepthook argument type must be ExceptHookArgs") s)
  else if type = SYSTEM_EXIT then (NONE, s)
  else
    let ((r, file), s) := W.find .stderr s
    if r < 0 then (0, s)
    else if file = 0 ∨ file = NONE then
      if thread = NONE then (NONE, s)
      else
        let (file, s) := W.obj (.attr thread "_stderr") s
        if file = 0 then (0, s)
        else if file = NONE then (NONE, s)
        else hookWith W file type value tb thread s
    else hookWith W file type value tb thread s

end PyLean.CoreLibs.Tmf
