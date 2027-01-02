/-!
The handles of threads of Modules/_threadmodule.c of CPython 3.15.2, in a build with the GIL: ThreadHandle, and _thread._ThreadHandle, the object around one.

Each call out of these functions is a `Call` with its arguments, and the world says what it answers, a number. It is given all of the state, for another thread can run while a mutex or a thread is waited for. Objects are numbers, and 0 is NULL.
-/

namespace PyLean.CoreLibs.Thn

inductive Call where
  /-- PyMutex_Lock() and PyMutex_Unlock() of the mutex of the handle -/
  | lock | unlock
  /-- HEAD_LOCK() and HEAD_UNLOCK() of the runtime -/
  | headLock | headUnlock
  /-- PyMem_RawCalloc() of a ThreadHandle: 0 for NULL -/
  | calloc
  | noMemory
  | rawFree
  | detachThread (os : Nat)
  | joinThread (os : Nat)
  /-- fprintf(stderr, text) -/
  | print (text : String)
  | raise (cls text : String)
  /-- PyThread_get_thread_ident_ex() -/
  | myIdent
  | finalizing
  /-- _PyEvent_Notify(&handle->thread_is_exiting), before it is set -/
  | notify
  /-- PyEvent_WaitTimed(&handle->thread_is_exiting, ns, detach) -/
  | waitTimed (ns : Int) (detach : Int)
  | deadlineInit (ns : Int)
  | deadlineGet (deadline : Int)
  | pendingCalls
  /-- _PyOnceFlag_CallOnce() when the flag is not set: not 0 when another thread has done it while this one waited -/
  | once
  /-- PyEval_SaveThread() and PyEval_RestoreThread() -/
  | detach | attach
  /-- type->tp_alloc(type, 0) -/
  | alloc
  | untrack | tpFree | decrefType
  /-- PyUnicode_FromFormat(format, tp_name, ident) -/
  | format (text : String) (ident : Nat)
  /-- PyLong_FromUnsignedLongLong() -/
  | ofNat (n : Nat)
  deriving DecidableEq

/-- A ThreadHandle; `mutex` is its byte, `once` tells that the flag is _Py_ONCE_INITIALIZED, `refs` is the count -/
structure Handle where
  ident : Nat
  os : Nat
  hasOs : Bool
  state : Nat
  mutex : Nat
  exiting : Bool
  once : Bool
  refs : Int
  deriving DecidableEq

def NOT_STARTED : Nat := 1
def STARTING : Nat := 2
def RUNNING : Nat := 3
def DONE : Nat := 4

/-- The handle, the two lists with the numbers of their handles, and the rest. A node is in its list when its `next` is not NULL. -/
structure Mem (S : Type) where
  h : Handle
  handles : List Nat
  shutdown : List Nat
  rest : S
  deriving DecidableEq

structure World (S : Type) where
  int : Call → Mem S → Int × Mem S
  /-- _PyTime_FromSecondsObject(&ns, o, _PyTime_ROUND_TIMEOUT): the result and ns -/
  seconds : Nat → Mem S → (Int × Int) × Mem S

variable {S : Type} (W : World S)
def World.act (c : Call) (m : Mem S) : Mem S := (W.int c m).2

/-- _threadmodule.c:156-162 -/
def getState (m : Mem S) : Nat × Mem S :=
  let m := W.act .lock m
  let state := m.h.state
  (state, W.act .unlock m)
/-- _threadmodule.c:165-170 -/
def setState (state : Nat) (m : Mem S) : Mem S :=
  let m := W.act .lock m
  let m := { m with h := { m.h with state := state } }
  W.act .unlock m
/-- _threadmodule.c:173-179 -/
def getIdent (m : Mem S) : Nat × Mem S :=
  let m := W.act .lock m
  let ident := m.h.ident
  (ident, W.act .unlock m)
/-- _threadmodule.c:182-191; `none` when has_os_handle is 0 -/
def getOs (m : Mem S) : Option Nat × Mem S :=
  let m := W.act .lock m
  let has := m.h.hasOs
  let os := if has then some m.h.os else none
  (os, W.act .unlock m)
/-- _threadmodule.c:194-199; the handle has the number `me` -/
def addShutdown (me : Nat) (m : Mem S) : Mem S :=
  let m := W.act .headLock m
  let m := { m with shutdown := m.shutdown ++ [me] }
  W.act .headUnlock m
/-- llist_for_each_safe() with llist_remove() of each node -/
def removeAll : List Nat → List Nat → List Nat
  | [], l => l
  | i :: is, l => removeAll is (l.filter (· ≠ i))
/-- _threadmodule.c:202-210 -/
def clearShutdown (m : Mem S) : Mem S :=
  let m := W.act .headLock m
  let m := { m with shutdown := removeAll m.shutdown m.shutdown }
  W.act .headUnlock m
/-- _threadmodule.c:213-220 -/
def removeShutdown (me : Nat) (m : Mem S) : Mem S :=
  let m := W.act .headLock m
  let m := if m.shutdown.contains me then { m with shutdown := m.shutdown.filter (· ≠ me) } else m
  W.act .headUnlock m
/-- _threadmodule.c:223-245: whether there is a handle -/
def new (me : Nat) (m : Mem S) : Bool × Mem S :=
  let (p, m) := W.int .calloc m
  if p = 0 then (false, W.act .noMemory m)
  else
    let m := { m with h := ⟨0, 0, false, NOT_STARTED, 0, false, false, 1⟩ }
    let m := W.act .headLock m
    let m := { m with handles := m.handles ++ [me] }
    (true, W.act .headUnlock m)
/-- _threadmodule.c:248-251 -/
def incref (m : Mem S) : Mem S := { m with h := { m.h with refs := m.h.refs + 1 } }
/-- _threadmodule.c:254-265 -/
def detachThread (m : Mem S) : Int × Mem S :=
  if !m.h.hasOs then (0, m)
  else
    let (r, m) := W.int (.detachThread m.h.os) m
    if r ≠ 0 then (-1, W.act (.print "detach_thread: failed detaching thread\n") m) else (0, m)
/-- _threadmodule.c:271-295 -/
def decref (me : Nat) (m : Mem S) : Mem S :=
  let old := m.h.refs
  let m := { m with h := { m.h with refs := old - 1 } }
  if old > 1 then m
  else
    let m := W.act .headLock m
    let m := if m.handles.contains me then { m with handles := m.handles.filter (· ≠ me) } else m
    let m := W.act .headUnlock m
    let m :=
      if m.h.state = RUNNING then
        let (r, m) := detachThread W m
        if r = 0 then { m with h := { m.h with state := DONE } } else m
      else m
    W.act .rawFree m
/-- _PyEvent_Notify(&handle->thread_is_exiting) -/
def notify (m : Mem S) : Mem S :=
  let m := W.act .notify m
  { m with h := { m.h with exiting := true } }
/-- The body of the loop of _threadmodule.c:308-328 for the handle with this number -/
def forkOne (current me : Nat) (m : Mem S) : Mem S :=
  if m.h.ident = current then m
  else if m.h.state = NOT_STARTED then m
  else
    let m := { m with h := { m.h with state := DONE } }
    let m := { m with h := { m.h with once := true } }
    let m := { m with h := { m.h with mutex := 0 } }
    let m := notify W m
    let m := { m with handles := m.handles.filter (· ≠ me) }
    removeShutdown W me m
/-- The loop over the handles of state->handles -/
def forkLoop (current : Nat) : List (Nat × Handle) → Mem S → List Handle × Mem S
  | [], m => ([], m)
  | (me, h) :: l, m =>
    let m := forkOne W current me { m with h := h }
    let h := m.h
    let (hs, m) := forkLoop current l m
    (h :: hs, m)
/-- _threadmodule.c:298-329 -/
def afterFork (l : List (Nat × Handle)) (m : Mem S) : List Handle × Mem S :=
  let (current, m) := W.int .myIdent m
  forkLoop W current.toNat l m
/-- Include/internal/pycore_lock.h:150-157 and Python/lock.c:331-387: the answer of `f` is 0, or below 0 when it has to be done again -/
def callOnce (f : Mem S → Int × Mem S) (m : Mem S) : Int × Mem S :=
  if m.h.once then (0, m)
  else
    let (done, m) := W.int .once m
    if done ≠ 0 then (0, { m with h := { m.h with once := true } })
    else
      let (r, m) := f m
      if r < 0 then (-1, m) else (0, { m with h := { m.h with once := true } })
/-- _threadmodule.c:503-520 -/
def joinThread (m : Mem S) : Int × Mem S :=
  let (os, m) := getOs W m
  match os with
  | some os =>
    let m := W.act .detach m
    let (err, m) := W.int (.joinThread os) m
    let m := W.act .attach m
    if err ≠ 0 then (-1, W.act (.raise "RuntimeError" "Failed joining thread") m) else (0, setState W DONE m)
  | none => (0, setState W DONE m)
/-- _threadmodule.c:523-531 -/
def checkStarted (m : Mem S) : Int × Mem S :=
  let (state, m) := getState W m
  if state < RUNNING then (-1, W.act (.raise "RuntimeError" "thread not started") m) else (0, m)
/-- Py_MAX(_PyDeadline_Get(deadline), 0), _threadmodule.c:574. The macro, Include/pymacro.h:122, is (((x) > (y)) ? (x) : (y)), so the time is asked for again when it was above 0. -/
def timeLeft (deadline : Int) (m : Mem S) : Int × Mem S :=
  let (x, m) := W.int (.deadlineGet deadline) m
  if x > 0 then W.int (.deadlineGet deadline) m else (0, m)
/-- The loop of _threadmodule.c:568-586: 1 when the thread exits, and else what the function returns; `none` without fuel -/
def waitLoop (deadline : Int) : Nat → Int → Mem S → Option (Int × Mem S)
  | 0, _, _ => none
  | n + 1, ns, m =>
    let (set, m) := W.int (.waitTimed ns 1) m
    if set ≠ 0 then some (1, m)
    else
      let (ns, m) := if deadline ≠ 0 then timeLeft W deadline m else (ns, m)
      if ns ≠ 0 then
        let (r, m) := W.int .pendingCalls m
        if r < 0 then some (-1, m) else waitLoop deadline n ns m
      else some (0, m)
/-- _threadmodule.c:549-563: -1 or 0 -/
def checkOther (m : Mem S) : Int × Mem S :=
  if !m.h.exiting then
    let (ident, m) := getIdent W m
    let (mine, m) := W.int .myIdent m
    if (ident : Int) = mine then (-1, W.act (.raise "RuntimeError" "Cannot join current thread") m)
    else
      let (f, m) := W.int .finalizing m
      if f ≠ 0 then (-1, W.act (.raise "PythonFinalizationError" "cannot join thread at interpreter shutdown") m) else (0, m)
  else (0, m)
/-- _threadmodule.c:534-594 -/
def join (fuel : Nat) (ns : Int) (m : Mem S) : Option (Int × Mem S) :=
  let (r, m) := checkStarted W m
  if r < 0 then some (-1, m)
  else
    let (r, m) := checkOther W m
    if r < 0 then some (-1, m)
    else
      let (deadline, m) := if ns ≠ -1 then W.int (.deadlineInit ns) m else (0, m)
      match waitLoop W deadline fuel ns m with
      | none => none
      | some (r, m) =>
        if r ≠ 1 then some (r, m)
        else
          let (r, m) := callOnce W (joinThread W) m
          if r = -1 then some (-1, m) else some (0, m)
/-- _threadmodule.c:597-608 -/
def setDoneOnce (m : Mem S) : Int × Mem S :=
  let (r, m) := detachThread W m
  if r < 0 then (-1, W.act (.raise "RuntimeError" "failed detaching handle") m)
  else
    let m := notify W m
    (0, setState W DONE m)
/-- _threadmodule.c:611-623 -/
def setDone (m : Mem S) : Int × Mem S :=
  let (r, m) := checkStarted W m
  if r < 0 then (-1, m)
  else
    let (r, m) := callOnce W (setDoneOnce W) m
    if r = -1 then (-1, m) else (0, m)

/-! The object; its results are numbers, with 0 for NULL. -/
/-- _threadmodule.c:635-658 -/
def objNew (me : Nat) (m : Mem S) : Int × Mem S :=
  let (ok, m) := new W me m
  if !ok then (0, m)
  else
    let (self, m) := W.int .alloc m
    if self = 0 then (0, decref W me m) else (self, m)
/-- _threadmodule.c:661-669 -/
def objDealloc (me : Nat) (m : Mem S) : Mem S :=
  let m := W.act .untrack m
  let m := decref W me m
  let m := W.act .tpFree m
  W.act .decrefType m
/-- _threadmodule.c:672-678 -/
def objRepr (m : Mem S) : Int × Mem S :=
  let (ident, m) := getIdent W m
  W.int (.format "<%s object: ident=%llu>" ident) m
/-- _threadmodule.c:681-685 -/
def objIdent (m : Mem S) : Int × Mem S :=
  let (ident, m) := getIdent W m
  W.int (.ofNat ident) m
/-- A result: an exception, None, True or False -/
inductive Res where
  | null | none | true | false
  deriving DecidableEq
/-- _threadmodule.c:688-709: an argument is `none` for None -/
def objJoin (fuel : Nat) (args : List (Option Nat)) (m : Mem S) : Option (Res × Mem S) :=
  if args.length > 1 then some (.null, W.act (.raise "TypeError" s!"join() takes at most 1 argument ({args.length} given)") m)
  else
    let (r, m) : Option Int × Mem S := match args with
      | some o :: _ => (let ((r, ns), m) := W.seconds o m; (if r < 0 then none else some ns, m))
      | _ => (some (-1), m)
    match r with
    | none => some (.null, m)
    | some ns =>
      match join W fuel ns m with
      | none => none
      | some (r, m) => if r < 0 then some (.null, m) else some (.none, m)
/-- _threadmodule.c:712-724 -/
def objIsDone (m : Mem S) : Res × Mem S :=
  if m.h.exiting then
    let (r, m) := callOnce W (joinThread W) m
    if r = -1 then (.null, m) else (.true, m)
  else (.false, m)
/-- _threadmodule.c:727-734 -/
def objSetDone (m : Mem S) : Res × Mem S :=
  let (r, m) := setDone W m
  if r < 0 then (.null, m) else (.none, m)

end PyLean.CoreLibs.Thn
