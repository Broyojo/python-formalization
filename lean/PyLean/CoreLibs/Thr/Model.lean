import PyLean.CoreLibs.Ptm.Model

/-!
Python/thread.c of CPython 3.15.2, as it is compiled for Linux with glibc: pthreads, CONDATTR_MONOTONIC, THREAD_STACK_SIZE 0 and _CS_GNU_LIBPTHREAD_VERSION are defined, HAVE_PTHREAD_STUBS is not. The static functions of Python/thread_pthread.h that the file calls are mirrored with it.

A lock is a pointer to a PyMutex, which is one byte. The functions of other files and of the system are in `World`.
-/

namespace PyLean.CoreLibs.Thr

inductive LockStatus where
  | failure | acquired | intr
  deriving DecidableEq, Repr

/-- What the file calls, over a state S, which has the memory, the exception that is set, the clock and the rest of the world. P is a pointer, K a pthread_key_t, O a Python object. -/
structure World (P K O S : Type) where
  /-- pthread_condattr_init(&ca) -/
  condattrInit : S → Int × S
  /-- pthread_condattr_setclock(&ca, clock) -/
  condattrSetclock : Int → S → Int × S
  /-- PyMem_RawMalloc() -/
  malloc : Nat → S → Option P × S
  /-- PyMem_RawFree() -/
  free : Option P → S → S
  /-- _PyMutex_LockTimed(m, timeout, flags) -/
  lockTimed : P → Int → Nat → S → LockStatus × S
  /-- PyMutex_Unlock(m) -/
  unlock : P → S → S
  /-- _PyMutex_at_fork_reinit(m), which writes 0 into the byte -/
  zero : P → S → S
  /-- PyTime_MonotonicRaw(): the time, which is 0 when there is no clock -/
  clock : S → Int × S
  /-- PyEval_SaveThread() -/
  detach : S → S
  /-- PyEval_RestoreThread() -/
  attach : S → S
  /-- _PyEval_MakePendingCalls(tstate) -/
  pending : S → Int × S
  /-- _PyTime_FromSecondsObject(&t, o, round): t, or `none` for -1 with an exception -/
  fromSeconds : O → Int → S → Option Int × S
  /-- PyErr_SetString(PyExc_<cls>, text) -/
  raise : (cls text : String) → S → S
  /-- PTHREAD_STACK_MIN, which glibc asks sysconf() for -/
  stackMin : Int
  attrInit : S → Int × S
  attrSetstacksize : Nat → S → Int × S
  attrDestroy : S → S
  /-- pthread_key_delete() of a key, or of a field that was never written -/
  keyDelete : Option K → S → Int × S
  /-- _PyStructSequence_InitBuiltin(interp, type, desc), by the name in desc -/
  initType : String → S → Int × S
  /-- PyStructSequence_New(type) -/
  newInfo : String → S → Option O × S
  /-- PyUnicode_FromString() -/
  str : String → S → Option O × S
  /-- confstr(_CS_GNU_LIBPTHREAD_VERSION, buffer, n): the int and the bytes of the buffer -/
  confstr : Nat → S → (Int × List Nat) × S
  /-- PyUnicode_DecodeFSDefaultAndSize() -/
  decode : List Nat → S → Option O × S
  /-- PyErr_Clear() -/
  clearExc : S → S
  decref : O → S → S
  /-- _PyStructSequence_FiniBuiltin(interp, type) -/
  finiType : String → S → S

/-- _PyRuntime.threads.initialized, the static lib_initialized, whether condattr_monotonic points to the attributes, and the stack size of the interpreter -/
structure Rt where
  initialized : Int
  lib : Int
  monotonic : Bool
  stacksize : Nat
  deriving DecidableEq, Repr

/-- Py_tss_t; `none` is a key that was never written -/
structure Key (K : Type) where
  created : Int
  key : Option K
  deriving DecidableEq

/-- PyObject *arg -/
inductive Arg (O : Type) where
  | null | none | obj (o : O)
  deriving DecidableEq

variable {P K O S : Type} (W : World P K O S)

/-- thread_pthread.h:123-136 -/
def initCondattr (rt : Rt) (s : S) : Rt × S :=
  let (_, s) := W.condattrInit s
  let (r, s) := W.condattrSetclock 1 s
  if r = 0 then ({ rt with monotonic := true }, s) else (rt, s)
/-- PyThread__init_thread(), thread_pthread.h:195-209 -/
def initLibrary (rt : Rt) (s : S) : Rt × S :=
  let rt := if rt.lib = 0 then { rt with lib := 1 } else rt
  initCondattr W rt s
/-- thread.c:48-55 -/
def initThread (rt : Rt) (s : S) : Rt × S :=
  if rt.initialized ≠ 0 then (rt, s) else initLibrary W { rt with initialized := 1 } s

/-- thread.c:80-92: the lock with its byte -/
def allocateLock (rt : Rt) (s : S) : Option (P × Nat) × Rt × S :=
  let (rt, s) := if rt.initialized = 0 then initThread W rt s else (rt, s)
  let (lock, s) := W.malloc 1 s
  (lock.map (·, 0), rt, s)
/-- thread.c:95-98 -/
def freeLock (lock : Option P) (s : S) : S := W.free lock s

/-- The largest PyTime_t -/
abbrev MAX : Int := Ptm.MAX
/-- _PyTime_FromMicrosecondsClamp(us) for us >= 0, pytime.c:142-176 and 555-559 -/
def nsClamp (us : Int) : Int := if MAX.tdiv 1000 < us then MAX else us * 1000
/-- _PyTime_AsMicroseconds(ns, _PyTime_ROUND_CEILING), pytime.c:731-838; q + 1 fits -/
def usCeiling (ns : Int) : Int := if ns ≥ 0 then (if ns.tmod 1000 ≠ 0 then ns.tdiv 1000 + 1 else ns.tdiv 1000) else ns.tdiv 1000
/-- _PyTime_AsMicroseconds(ns, _PyTime_ROUND_UP) -/
def usUp (ns : Int) : Int := if ns.tmod 1000 ≠ 0 then (if ns ≥ 0 then ns.tdiv 1000 + 1 else ns.tdiv 1000 - 1) else ns.tdiv 1000
/-- _PyDeadline_Init(t) for t > 0, pytime.c:1402-1408 and 116-130 -/
def deadlineInit (timeout : Int) (s : S) : Int × S :=
  let (now, s) := W.clock s
  (if now > MAX - timeout then MAX else now + timeout, s)

/-- thread.c:101-126 -/
def acquireTimed (lock : P) (microseconds intr : Int) (s : S) : LockStatus × S :=
  let timeout := if microseconds ≥ 0 then nsClamp microseconds else -1
  let flags := 0
  let flags := if intr ≠ 0 then flags ||| 4 else flags
  W.lockTimed lock timeout flags s
/-- thread.c:129-132 -/
def releaseLock (lock : P) (s : S) : S := W.unlock lock s
/-- thread.c:135-139 -/
def atForkReinit (lock : P) (s : S) : Int × S := (0, W.zero lock s)
/-- thread.c:142-145 -/
def acquireLock (lock : P) (waitflag : Int) (s : S) : LockStatus × S := acquireTimed W lock (if waitflag ≠ 0 then -1 else 0) 0 s

/-- thread.c:150-153 -/
def getStacksize (rt : Rt) : Nat := rt.stacksize
/-- _pythread_pthread_set_stacksize(), thread_pthread.h:446-483 -/
def setStacksize' (size : Nat) (rt : Rt) (s : S) : Int × Rt × S :=
  if size = 0 then (0, { rt with stacksize := 0 }, s)
  else
    let tssMin := if W.stackMin > 0x8000 then W.stackMin else 0x8000
    if (size : Int) ≥ tssMin then
      let (r, s) := W.attrInit s
      if r = 0 then
        let (rc, s) := W.attrSetstacksize size s
        let s := W.attrDestroy s
        if rc = 0 then (0, { rt with stacksize := size }, s) else (-1, rt, s)
      else (-1, rt, s)
    else (-1, rt, s)
/-- thread.c:161-168 -/
def setStacksize (size : Nat) (rt : Rt) (s : S) : Int × Rt × S := setStacksize' W size rt s

/-- PY_TIMEOUT_MAX -/
def TIMEOUT_MAX : Int := Int.tdiv 9223372036854775807 1000
/-- thread.c:172-203: the code and *timeout_p, `none` when it is not written -/
def parseTimeout (arg : Arg O) (blocking : Int) (s : S) : (Int × Option Int) × S :=
  match arg with
  | .null | .none => ((0, some (if blocking ≠ 0 then -1000000000 else 0)), s)
  | .obj o =>
    if blocking = 0 then ((-1, none), W.raise "ValueError" "can't specify a timeout for a non-blocking call" s)
    else match W.fromSeconds o 3 s with
      | (none, s) => ((-1, none), s)
      | (some timeout, s) =>
        if timeout < 0 then ((-1, none), W.raise "ValueError" "timeout value must be a non-negative number" s)
        else if usUp timeout > TIMEOUT_MAX then ((-1, none), W.raise "OverflowError" "timeout value is too large" s)
        else ((0, some timeout), s)

/-- thread.c:219-229: what r is -/
def attempt (lock : P) (timeout : Int) (s : S) : LockStatus × S :=
  let microseconds := usCeiling timeout
  let (r, s) := acquireTimed W lock 0 0 s
  if r = .failure ∧ microseconds ≠ 0 then
    let s := W.detach s
    let (r, s) := acquireTimed W lock microseconds 1 s
    (r, W.attach s)
  else (r, s)
/-- thread.c:231-247, after an interruption: what the function gives, or the new timeout for one more round -/
def interrupted (endtime timeout : Int) (s : S) : (LockStatus × S) ⊕ (Int × S) :=
  let (p, s) := W.pending s
  if p < 0 then .inl (.intr, s)
  else if timeout > 0 then
    let (now, s) := W.clock s
    let timeout := endtime - now
    if timeout < 0 then .inl (.failure, s) else .inr (timeout, s)
  else .inr (timeout, s)
/-- The loop of thread.c:217-248, for so many rounds; `none` is a loop that is not done by then -/
def rounds (lock : P) (endtime : Int) : Nat → Int → S → Option (LockStatus × S)
  | 0, _, _ => none
  | n + 1, timeout, s =>
    match attempt W lock timeout s with
    | (.intr, s) => match interrupted W endtime timeout s with
      | .inl x => some x
      | .inr (timeout, s) => rounds lock endtime n timeout s
    | x => some x
/-- thread.c:206-251 -/
def retries (n : Nat) (lock : P) (timeout : Int) (s : S) : Option (LockStatus × S) :=
  let (endtime, s) := if timeout > 0 then deadlineInit W timeout s else (0, s)
  rounds W lock endtime n timeout s

/-- thread.c:260-268; 8 is sizeof(Py_tss_t) -/
def tssAlloc (s : S) : Option (P × Key K) × S :=
  match W.malloc 8 s with
  | (none, s) => (none, s)
  | (some p, s) => (some (p, ⟨0, none⟩), s)
/-- thread_pthread.h:589-602 -/
def tssDelete (key : Key K) (s : S) : Key K × S :=
  if key.created = 0 then (key, s)
  else
    let (_, s) := W.keyDelete key.key s
    ({ key with created := 0 }, s)
/-- thread.c:271-277 -/
def tssFree (key : Option (P × Key K)) (s : S) : S :=
  match key with
  | some (p, k) => let (_, s) := tssDelete W k s; W.free (some p) s
  | none => s
/-- thread.c:280-284 -/
def tssIsCreated (key : Key K) : Int := key.created

/-- thread.c:347-360: the third item, `none` for None -/
def version (s : S) : Option O × S :=
  let ((len, buffer), s) := W.confstr 255 s
  let (value, s) :=
    if 1 < len ∧ len < 255 then
      match W.decode (buffer.take (len - 1).toNat) s with
      | (none, s) => (none, W.clearExc s)
      | (some v, s) => (some v, s)
    else (none, s)
  (value, s)
/-- thread.c:309-362: the object and its items -/
def getInfo (s : S) : Option (O × List (Option O)) × S :=
  match W.initType "sys.thread_info" s with
  | (r, s) =>
    if r < 0 then (none, s)
    else match W.newInfo "sys.thread_info" s with
      | (none, s) => (none, s)
      | (some info, s) =>
        match W.str "pthread" s with
        | (none, s) => (none, W.decref info s)
        | (some name, s) =>
          match W.str "pymutex" s with
          | (none, s) => (none, W.decref info s)
          | (some lock, s) =>
            let (v, s) := version W s
            (some (info, [some name, some lock, v]), s)
/-- thread.c:366-369 -/
def finiType (s : S) : S := W.finiType "sys.thread_info" s

end PyLean.CoreLibs.Thr
