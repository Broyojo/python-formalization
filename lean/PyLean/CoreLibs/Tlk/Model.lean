import PyLean.CoreLibs.Thr.Proofs

/-!
The lock objects of Modules/_threadmodule.c of CPython 3.15.2, _thread.lock and _thread.RLock, in a build with the GIL for 64-bit Linux. The five functions for a _PyRecursiveMutex that they call, Python/lock.c:389-454, are mirrored with them.

The state has the fields of the one object that the function works on, and the rest of the world. Another thread can change the fields while an outside call waits or runs Python code, so each outside call is given all of it.
-/

namespace PyLean.CoreLibs.Tlk
open Thr (LockStatus)

/-- The PyMutex of the object, one byte, whose lowest bit says that it is locked; for an RLock also the ident of its owner and the number of times that it was taken after the first -/
structure Mem (S : Type) where
  bits : Nat
  thread : Nat
  level : Nat
  rest : S
  deriving DecidableEq, Repr

/-- What the functions call. O is an object, P the address of a lock object, T a type. -/
structure World (O P T S : Type) where
  /-- PyThread_get_thread_ident_ex(), and the ident is not 0 -/
  ident : Nat
  /-- _PyTime_FromSecondsObject(&t, o, round): t, or `none` for -1 with an exception -/
  fromSeconds : O → Int → Mem S → Option Int × Mem S
  /-- PyErr_SetString(PyExc_<cls>, text) -/
  raise : (cls text : String) → Mem S → Mem S
  /-- PyErr_Occurred() -/
  failed : Mem S → Bool
  /-- _PyMutex_LockTimed(m, timeout, flags) of the mutex of the object -/
  lockTimed : Int → Nat → Mem S → LockStatus × Mem S
  /-- PyMutex_Lock(m) -/
  lock : Mem S → Mem S
  /-- _PyMutex_TryUnlock(m) -/
  tryUnlock : Mem S → Int × Mem S
  /-- PyMutex_Unlock(m) -/
  unlock : Mem S → Mem S
  /-- PyUnicode_FromFormat(), by the text -/
  str : String → Mem S → Option O × Mem S
  /-- PyLong_FromSize_t() and PyLong_FromLong() -/
  int : Nat → Mem S → Option O × Mem S
  /-- Py_BuildValue("nK", count, owner) -/
  pair : Int → Nat → Mem S → Option O × Mem S
  /-- PyArg_Parse(state, "(nK):_acquire_restore", &count, &owner) -/
  parse : O → Mem S → Option (Int × Nat) × Mem S
  /-- type->tp_alloc(type, 0) -/
  alloc : T → S → Option P × S
  /-- PyObject_GC_UnTrack() -/
  untrack : P → S → S
  /-- PyObject_ClearWeakRefs() -/
  clearWeakrefs : P → S → S
  typeOf : P → S → T
  /-- type->tp_free(self) -/
  free : T → P → S → S
  /-- Py_DECREF(type) -/
  decref : T → S → S

variable {O P T S : Type} (W : World O P T S)

def size (x : Int) : Nat := (x % 2 ^ 64).toNat
/-- (Py_ssize_t)x -/
def ssize (x : Nat) : Int := if x < 2 ^ 63 then x else (x : Int) - 2 ^ 64

/-- PyMutex_IsLocked(), pycore_lock.h -/
def isLocked (m : Mem S) : Bool := decide (m.bits % 2 ≠ 0)

/-- _threadmodule.c:793-814: what is made of *timeout -/
def checkTimeout (blocking : Int) : Option Int × Mem S → Option Int × Mem S
  | (none, m) => (none, m)
  | (some timeout, m) =>
    let unset := -1000000000
    if blocking = 0 ∧ timeout ≠ unset then (none, W.raise "ValueError" "can't specify a timeout for a non-blocking call" m)
    else if timeout < 0 ∧ timeout ≠ unset then (none, W.raise "ValueError" "timeout value must be a non-negative number" m)
    else if blocking = 0 then (some 0, m)
    else if timeout ≠ unset then
      let microseconds := Thr.usUp timeout
      if microseconds > Thr.TIMEOUT_MAX then (none, W.raise "OverflowError" "timeout value is too large" m) else (some timeout, m)
    else (some timeout, m)
/-- _threadmodule.c:780-815: *timeout, or `none` for -1 -/
def parseTimeout (obj : Option O) (blocking : Int) (m : Mem S) : Option Int × Mem S :=
  checkTimeout W blocking (match obj with | some o => W.fromSeconds o 3 m | none => (some (-1000000000), m))

/-- _threadmodule.c:846-853 and 1106-1113: the bool, or `none` for NULL -/
def outcome (r : LockStatus × Mem S) : Option Bool × Mem S :=
  if r.1 = .intr then (none, r.2)
  else if r.1 = .failure ∧ W.failed r.2 then (none, r.2)
  else (some (decide (r.1 = .acquired)), r.2)
/-- _PY_LOCK_PYTHONLOCK | _PY_LOCK_HANDLE_SIGNALS | _PY_LOCK_DETACH -/
def flags : Nat := 8 ||| 2 ||| 1
/-- _threadmodule.c:832-854 -/
def lockAcquire (blocking : Int) (timeout : Option O) (m : Mem S) : Option Bool × Mem S :=
  match parseTimeout W timeout blocking m with
  | (none, m) => (none, m)
  | (some timeout, m) => outcome W (W.lockTimed timeout flags m)
/-- _threadmodule.c:863-868 -/
def lockAcquireLock (blocking : Int) (timeout : Option O) (m : Mem S) : Option Bool × Mem S := lockAcquire W blocking timeout m
/-- _threadmodule.c:881-891: None, or `false` for NULL -/
def lockRelease (m : Mem S) : Bool × Mem S :=
  let (r, m) := W.tryUnlock m
  if r < 0 then (false, W.raise "RuntimeError" "release unlocked lock" m) else (true, m)
/-- _threadmodule.c:900-904 -/
def lockReleaseLock (m : Mem S) : Bool × Mem S := lockRelease W m
/-- _threadmodule.c:913-917 -/
def lockEnter (m : Mem S) : Option Bool × Mem S := lockAcquire W 1 none m
/-- _threadmodule.c:930-935 -/
def lockExit (_type _value _tb : O) (m : Mem S) : Bool × Mem S := lockRelease W m
/-- _threadmodule.c:945-949 -/
def lockLocked (m : Mem S) : Bool := isLocked m
/-- _threadmodule.c:958-962 -/
def lockLockedLock (m : Mem S) : Bool := lockLocked m

/-- %p of an address -/
def pointer (p : Nat) : String := "0x" ++ String.ofList ((Nat.toDigits 16 p))
/-- _threadmodule.c:965-970; p is the address, name the tp_name of its type -/
def lockRepr (p : Nat) (name : String) (m : Mem S) : Option O × Mem S :=
  W.str ("<" ++ (if isLocked m then "locked" else "unlocked") ++ " " ++ name ++ " object at " ++ pointer p ++ ">") m
/-- _threadmodule.c:978-983 -/
def lockAtFork (m : Mem S) : Bool × Mem S := (true, { m with bits := 0 })
/-- _threadmodule.c:992-1001: the object and its byte -/
def lockNew (type : T) (s : S) : Option (P × Nat) × S :=
  match W.alloc type s with
  | (none, s) => (none, s)
  | (some self, s) => (some (self, 0), s)
/-- _threadmodule.c:769-776 -/
def lockDealloc (self : P) (s : S) : S :=
  let s := W.untrack self s
  let s := W.clearWeakrefs self s
  let tp := W.typeOf self s
  let s := W.free tp self s
  W.decref tp s

/-! Python/lock.c:389-454 -/
def ownedBy (m : Mem S) (tid : Nat) : Bool := decide (m.thread = tid)
def ownedHere (m : Mem S) : Bool := ownedBy m W.ident
def recLock (m : Mem S) : Mem S :=
  if ownedBy m W.ident then { m with level := size (m.level + 1) }
  else
    let m := W.lock m
    { m with thread := W.ident }
def recLockTimed (timeout : Int) (flags : Nat) (m : Mem S) : LockStatus × Mem S :=
  if ownedBy m W.ident then (.acquired, { m with level := size (m.level + 1) })
  else
    let (s, m) := W.lockTimed timeout flags m
    if s = .acquired then (s, { m with thread := W.ident }) else (s, m)
def recTryUnlock (m : Mem S) : Int × Mem S :=
  if !ownedBy m W.ident then (-1, m)
  else if m.level > 0 then (0, { m with level := m.level - 1 })
  else (0, W.unlock { m with thread := 0 })

/-- _threadmodule.c:1055-1058 -/
def rlockLocked' (m : Mem S) : Bool := isLocked m
/-- _threadmodule.c:1061-1068 -/
def rlockDealloc (self : P) (s : S) : S :=
  let s := W.untrack self s
  let s := W.clearWeakrefs self s
  let tp := W.typeOf self s
  let s := W.free tp self s
  W.decref tp s
/-- _threadmodule.c:1092-1114 -/
def rlockAcquire (blocking : Int) (timeout : Option O) (m : Mem S) : Option Bool × Mem S :=
  match parseTimeout W timeout blocking m with
  | (none, m) => (none, m)
  | (some timeout, m) => outcome W (recLockTimed W timeout flags m)
/-- _threadmodule.c:1123-1127 -/
def rlockEnter (m : Mem S) : Option Bool × Mem S := rlockAcquire W 1 none m
/-- _threadmodule.c:1145-1154 -/
def rlockRelease (m : Mem S) : Bool × Mem S :=
  let (r, m) := recTryUnlock W m
  if r < 0 then (false, W.raise "RuntimeError" "cannot release un-acquired lock" m) else (true, m)
/-- _threadmodule.c:1168-1173 -/
def rlockExit (_type _value _tb : O) (m : Mem S) : Bool × Mem S := rlockRelease W m
/-- _threadmodule.c:1182-1187 -/
def rlockLocked (m : Mem S) : Bool := rlockLocked' m
/-- _threadmodule.c:1198-1212 -/
def acquireRestore (state : O) (m : Mem S) : Bool × Mem S :=
  match W.parse state m with
  | (none, m) => (false, m)
  | (some (count, owner), m) =>
    let m := recLock W m
    let m := { m with thread := owner }
    (true, { m with level := size (size count - 1) })
/-- _threadmodule.c:1222-1236; _PyRecursiveMutex_Unlock() cannot fail here -/
def releaseSave (m : Mem S) : Option O × Mem S :=
  if !ownedHere W m then (none, W.raise "RuntimeError" "cannot release un-acquired lock" m)
  else
    let owner := m.thread
    let count := ssize (size (m.level + 1))
    let m := { m with level := 0 }
    let (_, m) := recTryUnlock W m
    W.pair count owner m
/-- _threadmodule.c:1246-1253 -/
def recursionCount (m : Mem S) : Option O × Mem S := if ownedHere W m then W.int (size (m.level + 1)) m else W.int 0 m
/-- _threadmodule.c:1263-1268 -/
def isOwned (m : Mem S) : Bool := ownedHere W m
/-- _threadmodule.c:1276-1285: the object, and the byte, the owner and the level -/
def rlockNew (type : T) (s : S) : Option (P × Nat × Nat × Nat) × S :=
  match W.alloc type s with
  | (none, s) => (none, s)
  | (some self, s) => (some (self, 0, 0, 0), s)
/-- _threadmodule.c:1288-1305 -/
def rlockRepr (p : Nat) (name : String) (m : Mem S) : Option O × Mem S :=
  let owner := m.thread
  let locked := rlockLocked' m
  let count := if locked then size (m.level + 1) else 0
  W.str ("<" ++ (if locked then "locked" else "unlocked") ++ " " ++ name ++ " object owner=" ++ toString owner ++ " count=" ++ toString count ++ " at " ++ pointer p ++ ">") m
/-- _threadmodule.c:1314-1319 -/
def rlockAtFork (m : Mem S) : Bool × Mem S := (true, { m with bits := 0, thread := 0, level := 0 })

end PyLean.CoreLibs.Tlk
