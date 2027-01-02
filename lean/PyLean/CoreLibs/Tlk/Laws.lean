import PyLean.CoreLibs.Tlk.Model

/-! What the methods of _thread.lock and _thread.RLock do. -/

namespace PyLean.CoreLibs.Tlk
open Thr (LockStatus)
variable {O P T S : Type}

/-- -1 second: no limit -/
def UNSET : Int := -1000000000
/-- The timeout of acquire(), in nanoseconds: an exception, 0 when it does not block, or the time -/
def timeOf (W : World O P T S) (blocking : Int) : Option O → Mem S → Option Int × Mem S
  | none, m => (some (if blocking = 0 then 0 else UNSET), m)
  | some o, m =>
    let r := W.fromSeconds o 3 m
    match r.1 with
    | none => (none, r.2)
    | some t =>
      if t = UNSET then (some (if blocking = 0 then 0 else UNSET), r.2)
      else if blocking = 0 then (none, W.raise "ValueError" "can't specify a timeout for a non-blocking call" r.2)
      else if t < 0 then (none, W.raise "ValueError" "timeout value must be a non-negative number" r.2)
      else if 9223372036854775000 < t then (none, W.raise "OverflowError" "timeout value is too large" r.2)
      else (some t, r.2)
/-- True for a lock that was taken, an exception after an interruption or when one is set, else False -/
def said (W : World O P T S) : LockStatus × Mem S → Option Bool × Mem S
  | (.acquired, m) => (some true, m)
  | (.intr, m) => (none, m)
  | (.failure, m) => (if W.failed m then none else some false, m)
/-- acquire() of a lock -/
def taken (W : World O P T S) (blocking : Int) (timeout : Option O) (m : Mem S) : Option Bool × Mem S :=
  let t := timeOf W blocking timeout m
  match t.1 with
  | none => (none, t.2)
  | some ns => said W (W.lockTimed ns 11 t.2)
/-- acquire() of an RLock: the owner only counts, and a new owner writes itself down -/
def takenAgain (W : World O P T S) (blocking : Int) (timeout : Option O) (m : Mem S) : Option Bool × Mem S :=
  let t := timeOf W blocking timeout m
  match t.1 with
  | none => (none, t.2)
  | some ns =>
    if t.2.thread = W.ident then (some true, { t.2 with level := (t.2.level + 1) % 2 ^ 64 })
    else match W.lockTimed ns 11 t.2 with
      | (.acquired, m) => (some true, { m with thread := W.ident })
      | r => said W r
/-- release() of a lock, by any thread -/
def freed (W : World O P T S) (m : Mem S) : Bool × Mem S :=
  let r := W.tryUnlock m
  if r.1 < 0 then (false, W.raise "RuntimeError" "release unlocked lock" r.2) else (true, r.2)
/-- release() of an RLock, by its owner -/
def freedOnce (W : World O P T S) (m : Mem S) : Bool × Mem S :=
  if m.thread ≠ W.ident then (false, W.raise "RuntimeError" "cannot release un-acquired lock" m)
  else if m.level = 0 then (true, W.unlock { m with thread := 0 })
  else (true, { m with level := m.level - 1 })
/-- The end of an object: the weak references are cleared while it is whole, its memory goes back, and then its reference to the type -/
def gone (W : World O P T S) (p : P) (s : S) : S :=
  let s := W.clearWeakrefs p (W.untrack p s)
  W.decref (W.typeOf p s) (W.free (W.typeOf p s) p s)

structure Fns (O P T S : Type) where
  time : World O P T S → Option O → Int → Mem S → Option Int × Mem S
  acquire : World O P T S → Int → Option O → Mem S → Option Bool × Mem S
  acquireLock : World O P T S → Int → Option O → Mem S → Option Bool × Mem S
  release : World O P T S → Mem S → Bool × Mem S
  releaseLock : World O P T S → Mem S → Bool × Mem S
  enter : World O P T S → Mem S → Option Bool × Mem S
  exit : World O P T S → O → O → O → Mem S → Bool × Mem S
  locked : Mem S → Bool
  lockedLock : Mem S → Bool
  repr : World O P T S → Nat → String → Mem S → Option O × Mem S
  atFork : Mem S → Bool × Mem S
  new : World O P T S → T → S → Option (P × Nat) × S
  dealloc : World O P T S → P → S → S
  rlocked' : Mem S → Bool
  rdealloc : World O P T S → P → S → S
  racquire : World O P T S → Int → Option O → Mem S → Option Bool × Mem S
  renter : World O P T S → Mem S → Option Bool × Mem S
  rrelease : World O P T S → Mem S → Bool × Mem S
  rexit : World O P T S → O → O → O → Mem S → Bool × Mem S
  rlocked : Mem S → Bool
  restore : World O P T S → O → Mem S → Bool × Mem S
  save : World O P T S → Mem S → Option O × Mem S
  count : World O P T S → Mem S → Option O × Mem S
  owned : World O P T S → Mem S → Bool
  rnew : World O P T S → T → S → Option (P × Nat × Nat × Nat) × S
  rrepr : World O P T S → Nat → String → Mem S → Option O × Mem S
  ratFork : Mem S → Bool × Mem S
def fns : Fns O P T S := ⟨parseTimeout, lockAcquire, lockAcquireLock, lockRelease, lockReleaseLock, lockEnter, lockExit, lockLocked, lockLockedLock, lockRepr, lockAtFork, lockNew, lockDealloc,
  rlockLocked', rlockDealloc, rlockAcquire, rlockEnter, rlockRelease, rlockExit, rlockLocked, acquireRestore, releaseSave, recursionCount, isOwned, rlockNew, rlockRepr, rlockAtFork⟩

/-- The number of times that an RLock is held -/
def held (m : Mem S) : Nat := (m.level + 1) % 2 ^ 64

structure Law (F : Fns O P T S) : Prop where
  time : ∀ W o b m, F.time W o b m = timeOf W b o m
  acquire : ∀ W b o m, F.acquire W b o m = taken W b o m
  acquireLock : ∀ W b o m, F.acquireLock W b o m = taken W b o m
  release : ∀ W m, F.release W m = freed W m
  releaseLock : ∀ W m, F.releaseLock W m = freed W m
  enter : ∀ W m, F.enter W m = said W (W.lockTimed UNSET 11 m)
  exit : ∀ W t v tb m, F.exit W t v tb m = freed W m
  locked : ∀ m, F.locked m = decide (m.bits % 2 = 1)
  lockedLock : ∀ m, F.lockedLock m = decide (m.bits % 2 = 1)
  repr : ∀ W p n m, F.repr W p n m = W.str (if m.bits % 2 = 1 then s!"<locked {n} object at {pointer p}>" else s!"<unlocked {n} object at {pointer p}>") m
  atFork : ∀ m, F.atFork m = (true, { m with bits := 0 })
  new : ∀ W t s, F.new W t s = ((W.alloc t s).1.map fun p => (p, 0), (W.alloc t s).2)
  dealloc : ∀ W p s, F.dealloc W p s = gone W p s
  rlocked' : ∀ m, F.rlocked' m = decide (m.bits % 2 = 1)
  rdealloc : ∀ W p s, F.rdealloc W p s = gone W p s
  racquire : ∀ W b o m, F.racquire W b o m = takenAgain W b o m
  renter : ∀ W m, F.renter W m = takenAgain W 1 none m
  rrelease : ∀ W m, F.rrelease W m = freedOnce W m
  rexit : ∀ W t v tb m, F.rexit W t v tb m = freedOnce W m
  rlocked : ∀ m, F.rlocked m = decide (m.bits % 2 = 1)
  restore : ∀ W o m, F.restore W o m =
    match W.parse o m with
    | (none, m) => (false, m)
    | (some (n, t), m) => (true, { (if m.thread = W.ident then m else W.lock m) with thread := t, level := ((n - 1) % 2 ^ 64).toNat })
  save : ∀ W m, F.save W m =
    if m.thread ≠ W.ident then (none, W.raise "RuntimeError" "cannot release un-acquired lock" m)
    else W.pair (ssize (held m)) W.ident (W.unlock { m with thread := 0, level := 0 })
  count : ∀ W m, F.count W m = W.int (if m.thread = W.ident then held m else 0) m
  owned : ∀ W m, F.owned W m = decide (m.thread = W.ident)
  rnew : ∀ W t s, F.rnew W t s = ((W.alloc t s).1.map fun p => (p, 0, 0, 0), (W.alloc t s).2)
  rrepr : ∀ W p n m, F.rrepr W p n m = W.str (if m.bits % 2 = 1 then s!"<locked {n} object owner={m.thread} count={held m} at {pointer p}>" else s!"<unlocked {n} object owner={m.thread} count=0 at {pointer p}>") m
  ratFork : ∀ m, F.ratFork m = (true, ⟨0, 0, 0, m.rest⟩)

end PyLean.CoreLibs.Tlk
