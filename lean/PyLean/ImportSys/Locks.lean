import PyLean.ImportSys.Base
import PyLean.ImportSys.Deadlock

/-!
Module locks of `Lib/importlib/_bootstrap.py` (CPython 3.15.2): `_WeakValueDictionary`
(`:61-135`), `_BlockingOnManager` (`:155-175`), `_ModuleLock` (`:226-389`), `_DummyModuleLock`
(`:392-410`), `_ModuleLockManager` (`:413-424`), `_get_module_lock` (`:429-463`),
`_lock_unlock_module` (`:466-480`) and `_ImportLockContext` (`:1116-1128`).

Scope, stated once:
* One running thread, `me` (`_thread.get_ident()`). Other threads appear only as the owners of
  locks and the keys of `_blocking_on` lists that a caller set up; they never run. So the blocking
  `self.wakeup.acquire()` of `_ModuleLock.acquire` (`:362`) waits for ever: the model ends the
  whole run there with the outcome `blocked` and the state at that moment, and the second turn of
  the `while True` loop (which needs another thread's `release`) is not modelled.
* Object lifetime follows CPython's reference counting, which frees an object as soon as its last
  strong reference goes. A `_ModuleLock` dies when no caller variable (`Lock.refs`) and no live
  `_List` holds it; a `_List` dies when neither its caller (`LList.held`) nor the
  `_BlockingOnManager` that made it holds it. A death runs the weakref callbacks at once. A
  local variable of a function that raised is released once the caller has handled the exception.
* `_thread` is set (`_setup` has run), so `_get_module_lock` makes `_ModuleLock`s; the dummy class
  is modelled on its own. Module names are `str`. The items of a `_List` are `_ModuleLock`s, whose
  `==` is identity. `id(obj)` is `LS.idOf`. Weakref callbacks of one object run in `data` order.
* `_imp.acquire_lock`/`release_lock` (`Python/import.c:5014-5042`) act on a recursive mutex whose
  depth for this thread is `LS.implock`.
-/

namespace PyLean.ImportSys.Locks

open PyLean.ImportSys

def runtimeError (m : String) : Exc := { cls := "RuntimeError", msg := m }
def assertionError : Exc := { cls := "AssertionError", msg := "" }

/-! ### `_WeakValueDictionary`, `:61-135` -/

/-- An instance: `data` maps each key to a `KeyedRef` (a weak reference to object `r`, with
`.key`), in insertion order; `pending` is `_pending_removals`; `iterating` is
`bool(self._iterating)`. Values are object ids whose liveness is given separately. -/
structure WVD (κ : Type) where
  data : List (κ × Nat) := []
  pending : List κ := []
  iterating : Bool := false
  deriving Repr, DecidableEq, Inhabited

section WVDOps
variable {κ : Type} [DecidableEq κ]

/-- `del d[k]`. -/
def eraseKey (k : κ) (d : List (κ × Nat)) : List (κ × Nat) := d.filter fun p => !decide (p.1 = k)

/-- `d[k] = v`: an existing key keeps its place, a new key goes last. -/
def setKey (k : κ) (v : Nat) : List (κ × Nat) → List (κ × Nat)
  | [] => [(k, v)]
  | (k', w) :: rest => if k' = k then (k', v) :: rest else (k', w) :: setKey k v rest

/-- `d[k]()` with `KeyError` read as `None`: the referent of `k`'s weak reference if alive. -/
def liveLookup (alive : Nat → Bool) (d : List (κ × Nat)) (k : κ) : Option Nat :=
  match d.lookup k with
  | some r => if alive r then some r else none
  | none => none

/-- `_weakref._remove_dead_weakref(d, key)`, `Modules/_weakref.c:55-63`: `_PyDict_DelItemIf`
with `is_dead_weakref` deletes `d[key]` iff it is present and dead; a missing key is no error
(`Objects/dictobject.c:3002-3003`). -/
def removeDead (alive : Nat → Bool) (d : List (κ × Nat)) (k : κ) : List (κ × Nat) :=
  match d.lookup k with
  | some r => if alive r then d else eraseKey k d
  | none => d

/-- The `while True: key = pop()` loop of `_commit_removals`, `:104-109`, over the keys in the
order `pop()` takes them (last first); `IndexError` on the empty list ends it. -/
def commitLoop (alive : Nat → Bool) : List κ → List (κ × Nat) → List (κ × Nat)
  | [], d => d
  | k :: ks, d => commitLoop alive ks (removeDead alive d k)

/-- `_commit_removals`, `:101-109`. -/
def commitRemovals (alive : Nat → Bool) (w : WVD κ) : WVD κ :=
  { w with data := commitLoop alive w.pending.reverse w.data, pending := [] }

/-- `clear`, `:96-99`; `__init__` (`:64-94`) defines `KeyedRef` and then calls it. -/
def wvdClear (_w : WVD κ) : WVD κ := { data := [], pending := [], iterating := false }
def wvdInit : WVD κ := wvdClear {}

/-- `if self._pending_removals: self._commit_removals()`. -/
def commitIfPending (alive : Nat → Bool) (w : WVD κ) : WVD κ :=
  if w.pending.isEmpty then w else commitRemovals alive w

/-- `get(key, default)`, `:111-122`: `none` stands for `default`. -/
def wvdGet (alive : Nat → Bool) (w : WVD κ) (k : κ) : WVD κ × Option Nat :=
  let w := commitIfPending alive w
  match w.data.lookup k with
  | none => (w, none)
  | some r => if alive r then (w, some r) else (w, none)

/-- The `default` of `setdefault`: an object (id) or one whose type has no weak references
(`None`, say), for which `KeyedRef(default, key)` raises `TypeError`
(`Objects/weakrefobject.c:419`). -/
inductive Dflt where
  | obj (id : Nat)
  | noWeak (tp : String)
  deriving Repr, DecidableEq

/-- `setdefault(key, default)`, `:124-135`; an exception leaves the state it reached. -/
def wvdSetdefault (alive : Nat → Bool) (w : WVD κ) (k : κ) (dflt : Dflt) :
    WVD κ × Except Exc Nat :=
  -- try: o = self.data[key]() except KeyError: o = None
  match liveLookup alive w.data k with
  | some o => (w, .ok o)
  | none =>
    let w := commitIfPending alive w
    match dflt with
    | .noWeak tp => (w, .error (.typeError s!"cannot create weak reference to '{tp}' object"))
    | .obj d => ({ w with data := setKey k d w.data }, .ok d)

/-- The weakref callback `KeyedRef.remove`, `:80-89`, of every `KeyedRef` in `data` whose referent
`v` just died (`alive` already says it is dead): append the key to `_pending_removals` while
iterating, else `_remove_dead_weakref(self.data, wr.key)`. -/
def onDeath (alive : Nat → Bool) (v : Nat) (w : WVD κ) : WVD κ :=
  (w.data.filter fun p => p.2 = v).foldl (fun w p =>
    if w.iterating then { w with pending := w.pending ++ [p.1] }
    else { w with data := removeDead alive w.data p.1 }) w

end WVDOps

/-! ### Lock state -/

/-- A `_ModuleLock` instance: `owner`, `len(count)`, `len(waiters)`, whether `wakeup` is held;
`refs` counts the caller variables holding it, `alive` is false once it was freed. -/
structure Lock where
  name : String
  owner : Option Nat := none
  count : Nat := 0
  waiters : Nat := 0
  wakeup : Bool := false
  refs : Nat := 0
  alive : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A `_List` of locks: its items (lock ids), whether a caller holds it, whether it is alive. -/
structure LList where
  items : List Nat := []
  held : Bool := false
  alive : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A `_DummyModuleLock` instance (`name`, `count`). -/
structure Dummy where
  name : String
  count : Int
  deriving Repr, DecidableEq

/-- The state: the running thread, every lock and `_List` ever made (by id), `_blocking_on`,
`_module_locks` (name to the lock its weak reference points to) and the import-lock depth. -/
structure LS where
  me : Nat
  locks : List Lock := []
  lists : List LList := []
  blocking : WVD Nat := {}
  modLocks : List (String × Nat) := []
  implock : Nat := 0
  /-- `id(lock)` as `str()` prints it. -/
  idOf : Nat → String := fun i => s!"<id {i}>"
  /-- The difftest caller's own variables (its lock references, the `_List` it made for each
  thread, its `_DummyModuleLock`s); no model function reads them. -/
  cHeld : List (Option Nat) := []
  cLists : List (Nat × Nat) := []
  cDummies : List Dummy := []

def LS.lock (s : LS) (i : Nat) : Lock := s.locks.getD i default
def LS.list (s : LS) (i : Nat) : LList := s.lists.getD i default
def LS.listAlive (s : LS) (i : Nat) : Bool := (s.list i).alive

/-- Outcome of a run: a value, a raised exception, or the thread blocks for ever. -/
inductive Out (α : Type) where
  | ok (a : α)
  | err (e : Exc)
  | blocked

/-- Lock code: a state transformer that may raise or block; neither undoes changes. -/
def LM (α : Type) : Type := LS → LS × Out α

instance : Monad LM where
  pure a s := (s, .ok a)
  bind x f s :=
    match x s with
    | (s1, .ok a) => f a s1
    | (s1, .err e) => (s1, .err e)
    | (s1, .blocked) => (s1, .blocked)

def getS : LM LS := fun s => (s, .ok s)
def modifyS (f : LS → LS) : LM Unit := fun s => (f s, .ok ())
def throwL {α : Type} (e : Exc) : LM α := fun s => (s, .err e)
def blockL {α : Type} : LM α := fun s => (s, .blocked)

/-- `try: x except BaseException as e: ...`, as a value: a block is not an exception. -/
def tryL {α : Type} (x : LM α) : LM (Except Exc α) := fun s =>
  match x s with
  | (s1, .ok a) => (s1, .ok (.ok a))
  | (s1, .err e) => (s1, .ok (.error e))
  | (s1, .blocked) => (s1, .blocked)

/-- `try: x finally: fin` (also the exit of a `with`): `fin`'s exception replaces `x`'s outcome. -/
def finallyL {α : Type} (x : LM α) (fin : LM Unit) : LM α := fun s =>
  match x s with
  | (s1, .blocked) => (s1, .blocked)
  | (s1, r) =>
    match fin s1 with
    | (s2, .ok ()) => (s2, r)
    | (s2, .err e) => (s2, .err e)
    | (s2, .blocked) => (s2, .blocked)

def updLock (i : Nat) (f : Lock → Lock) : LM Unit :=
  modifyS fun s => { s with locks := s.locks.modify i f }
def updList (i : Nat) (f : LList → LList) : LM Unit :=
  modifyS fun s => { s with lists := s.lists.modify i f }

/-! ### Lifetimes -/

/-- A `_List` dies: the `KeyedRef.remove` callbacks of `_blocking_on` run. -/
def listDies (lid : Nat) : LM Unit := modifyS fun s =>
  let s1 := { s with lists := s.lists.modify lid fun l => { l with alive := false } }
  { s1 with blocking := onDeath s1.listAlive lid s1.blocking }

/-- `_imp.acquire_lock()`, `Python/import.c:5014-5020`. -/
def impAcquire : LM Unit := modifyS fun s => { s with implock := s.implock + 1 }

/-- `_imp.release_lock()`, `Python/import.c:5031-5042`. -/
def impRelease : LM Unit := do
  let s ← getS
  if s.implock = 0 then throwL (runtimeError "not holding the import lock")
  modifyS fun s => { s with implock := s.implock - 1 }

/-- The weakref callback `cb` of `_get_module_lock`, `:444-453`, for the lock `L` registered under
`name`: `if _module_locks.get(name) is ref: del _module_locks[name]` under the import lock (the
weak reference made for `L` is the one `_module_locks` holds iff it maps `name` to `L`). -/
def lockCb (name : String) (L : Nat) : LM Unit := do
  impAcquire
  finallyL (modifyS fun s =>
    if s.modLocks.lookup name = some L then { s with modLocks := eraseKey name s.modLocks } else s)
    impRelease

/-- Free lock `L` if nothing holds it any more, running its weakref callback. -/
def gcLock (L : Nat) : LM Unit := do
  let s ← getS
  let lk := s.lock L
  if lk.alive ∧ lk.refs = 0 ∧ ¬ s.lists.any (fun l => l.alive ∧ L ∈ l.items) then
    updLock L fun l => { l with alive := false }
    lockCb lk.name L

/-- A caller variable holding lock `L` goes away. -/
def dropRef (L : Nat) : LM Unit := do
  updLock L fun l => { l with refs := l.refs - 1 }
  gcLock L

/-! ### `_BlockingOnManager`, `:155-175` -/

/-- `__init__` and `__enter__`, `:158-171`: `_blocking_on.setdefault(self.thread_id, _List())`
with the fresh `_List()` made first (it is freed at once if unused: nothing refers to it), then
`self.blocked_on.append(self.lock)`. Gives `blocked_on` and whether it is the fresh list. -/
def bomEnter (tid L : Nat) : LM (Nat × Bool) := fun s =>
  let fresh := s.lists.length
  let s1 := { s with lists := s.lists ++ [({} : LList)] }
  match wvdSetdefault s1.listAlive s1.blocking tid (.obj fresh) with
  | (w, .error e) => ({ s1 with blocking := w }, .err e)
  | (w, .ok lid) =>
    let s2 := { s1 with blocking := w }
    let s3 := if lid = fresh then s2
      else { s2 with lists := s2.lists.modify fresh fun l => { l with alive := false } }
    ({ s3 with lists := s3.lists.modify lid fun l => { l with items := l.items ++ [L] } },
      .ok (lid, decide (lid = fresh)))

/-- `__exit__`, `:173-175`: `self.blocked_on.remove(self.lock)` (first item that `is` the lock). -/
def bomExit (lid L : Nat) : LM Unit := do
  let s ← getS
  if L ∈ (s.list lid).items then updList lid fun l => { l with items := l.items.erase L }
  else throwL (.valueError "list.remove(x): x not in list")

/-- `with _BlockingOnManager(tid, L): body`. When the `with` ends the manager is freed, and with
it a fresh `blocked_on` list (no one else refers to it), which runs `KeyedRef.remove`. -/
def withBlockingOn {α : Type} (tid L : Nat) (body : LM α) : LM α := do
  let (lid, fresh) ← bomEnter tid L
  finallyL body (finallyL (bomExit lid L) (if fresh then listDies lid else pure ()))

/-! ### `_ModuleLock`, `:226-389` -/

/-- `_ModuleLock.__init__(name)`, `:232-286`: a free lock with no waiters and `wakeup` free;
the caller holds the new object. -/
def lockNew (name : String) : LM Nat := fun s =>
  ({ s with locks := s.locks ++ [{ name, refs := 1 }] }, .ok s.locks.length)

/-- `__repr__`, `:388-389`: `f'_ModuleLock({self.name!r}) at {id(self)}'`. -/
def lockRepr (s : LS) (L : Nat) : String :=
  "_ModuleLock(" ++ reprStr (s.lock L).name ++ ") at " ++ s.idOf L

/-- `locked`, `:385-386`: `bool(self.count)`. -/
def lockLocked (s : LS) (L : Nat) : Bool := (s.lock L).count != 0

/-- The graph `_has_deadlocked` walks: `blocking_on.get(tid)` is the list of a live `KeyedRef`
(a dead one reads as missing), and each lock leads to its owner. -/
def graphOf (s : LS) : Deadlock.Graph :=
  s.blocking.data.filterMap fun p =>
    if s.listAlive p.2 then some (p.1, (s.list p.2).items.map fun i => (s.lock i).owner) else none

/-- `has_deadlock`, `:288-302`: `_has_deadlocked(target_id=me, seen_ids=set(),
candidate_ids=[self.owner], blocking_on=_blocking_on)` (`Deadlock.hasDeadlocked`, `:183-223`).
Unless the owner is `me` (`target_id in candidate_ids`, `:200`), its first step is
`blocking_on.get(owner)`, which commits the pending removals (`:112-113`); after that `pending` is
empty and every `get` is a lookup of a live list. Recursion depth is bounded by the keys + 1. -/
def hasDeadlock (L : Nat) : LM Bool := fun s =>
  let owner := (s.lock L).owner
  if owner = some s.me then (s, .ok true)
  else
    let s1 := { s with blocking := commitIfPending s.listAlive s.blocking }
    match Deadlock.hasDeadlocked (graphOf s1) s.me (s1.blocking.data.length + 2) [] [owner] with
    | some (b, _) => (s1, .ok b)
    | none => (s1, .err .fuel)

def deadlockError (s : LS) (L : Nat) : Exc :=
  { cls := "_DeadlockError", msg := "deadlock detected by " ++ lockRepr s L }

/-- `acquire`, `:304-370`, one thread: inside `with _BlockingOnManager(tid, self)` and
`with self.lock` (an `RLock`, always free to this thread), an unowned lock or one this thread owns
is taken (`:313-324`); otherwise `has_deadlock()` raises `_DeadlockError` (`:340-341`); otherwise
`self.wakeup.acquire(False)` takes `wakeup` if free and counts a waiter (`:354-355`), and the
blocking `self.wakeup.acquire()` (`:362`) waits for ever. -/
def acquire (L : Nat) : LM Bool := do
  let tid := (← getS).me
  withBlockingOn tid L (do
    let lk := (← getS).lock L
    if lk.count = 0 ∨ lk.owner = some tid then
      updLock L fun l => { l with owner := some tid, count := l.count + 1 }
      pure true
    else
      if ← hasDeadlock L then
        throwL (deadlockError (← getS) L)
      let lk := (← getS).lock L
      if !lk.wakeup then updLock L fun l => { l with wakeup := true, waiters := l.waiters + 1 }
      blockL)

/-- `release`, `:372-383`. -/
def release (L : Nat) : LM Unit := do
  let s ← getS
  let lk := s.lock L
  if lk.owner ≠ some s.me then throwL (runtimeError "cannot release un-acquired lock")
  if lk.count = 0 then throwL assertionError
  updLock L fun l => { l with count := l.count - 1 }
  let lk := (← getS).lock L
  if lk.count = 0 then
    updLock L fun l => { l with owner := none }
    if lk.waiters > 0 then
      updLock L fun l => { l with waiters := l.waiters - 1 }
      -- `self.wakeup.release()`: `RuntimeError('release unlocked lock')` if it is free
      -- (`Modules/_threadmodule.c:886`)
      if lk.wakeup then updLock L fun l => { l with wakeup := false }
      else throwL (runtimeError "release unlocked lock")

/-! ### `_get_module_lock`, `_lock_unlock_module`, `_ModuleLockManager` -/

/-- `_get_module_lock(name)`, `:429-463`: under the import lock, the lock `_module_locks[name]()`
if its weak reference is alive, else a new `_ModuleLock(name)` registered with
`_module_locks[name] = _weakref.ref(lock, cb)`. The caller holds the result. -/
def getModuleLock (name : String) : LM Nat := do
  impAcquire
  finallyL (do
    let s ← getS
    match liveLookup (fun i => (s.lock i).alive) s.modLocks name with
    | some L =>
      updLock L fun l => { l with refs := l.refs + 1 }
      pure L
    | none =>
      let L ← lockNew name
      modifyS fun s => { s with modLocks := setKey name L s.modLocks }
      pure L)
    impRelease

/-- `_lock_unlock_module(name)`, `:466-480`: acquire then release, a `_DeadlockError` swallowed;
the local `lock` goes when the function returns or its exception has been handled. -/
def lockUnlockModule (name : String) : LM Unit := do
  let L ← getModuleLock name
  finallyL (do
    match ← tryL (acquire L) with
    | .error e => if e.cls = "_DeadlockError" then pure () else throwL e
    | .ok _ => release L)
    (dropRef L)

/-- `_ModuleLockManager.__init__` and `__enter__`, `:415-421`: `self._lock =
_get_module_lock(self._name)` (held by the manager), then `self._lock.acquire()`. -/
def mgrEnter (name : String) : LM Nat := do
  let L ← getModuleLock name
  let _ ← acquire L
  pure L

/-- `_ModuleLockManager.__exit__`, `:423-424`. -/
def mgrExit (L : Nat) : LM Unit := release L

/-- `with _ModuleLockManager(name): body`: if `__enter__` raises, `__exit__` does not run; the
manager, and its reference to the lock, go when the statement ends. -/
def withModuleLock {α : Type} (name : String) (body : LM α) : LM α := do
  let L ← getModuleLock name
  finallyL (do
    let _ ← acquire L
    finallyL body (mgrExit L))
    (dropRef L)

/-! ### `_DummyModuleLock`, `:392-410`, and `_ImportLockContext`, `:1116-1128` -/

/-- `__init__`, `:396-398`. -/
def dummyNew (name : String) : Dummy := { name, count := 0 }

/-- `acquire`, `:400-402`. -/
def dummyAcquire (d : Dummy) : Dummy × Bool := ({ d with count := d.count + 1 }, true)

/-- `release`, `:404-407`. -/
def dummyRelease (d : Dummy) : Except Exc Dummy :=
  if d.count = 0 then .error (runtimeError "cannot release un-acquired lock")
  else .ok { d with count := d.count - 1 }

/-- `__repr__`, `:409-410`; `ident` is `str(id(self))`. -/
def dummyRepr (ident : String) (d : Dummy) : String :=
  "_DummyModuleLock(" ++ reprStr d.name ++ ") at " ++ ident

/-- `_ImportLockContext.__enter__`, `:1122-1124`. -/
def ilcEnter : LM Unit := impAcquire

/-- `_ImportLockContext.__exit__(exc_type, exc_value, exc_traceback)`, `:1126-1128`, for any
arguments. -/
def ilcExit : LM Unit := impRelease

end PyLean.ImportSys.Locks
