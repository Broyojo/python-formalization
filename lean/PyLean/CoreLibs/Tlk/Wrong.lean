import PyLean.CoreLibs.Tlk.Proofs

/-! Wrong methods of the lock objects that the laws refute. -/

namespace PyLean.CoreLibs.Tlk
open Thr (LockStatus)
set_option maxRecDepth 20000

/-! A small world: the rest of the state is the log of the calls and whether an exception is set. -/
abbrev Log := List (Nat × List Int) × Bool
def say (t : Nat × List Int) (m : Mem Log) : Mem Log := { m with rest := (t :: m.rest.1, m.rest.2) }
def says (t : Nat × List Int) (s : Log) : Log := (t :: s.1, s.2)
def chars (t : String) : List Int := t.toList.map fun c => (c.toNat : Int)
def W0 : World Nat Nat Nat Log where
  ident := 7
  fromSeconds o r m := (some ((o : Int) * 1000 - 1000000000), say (1, [(o : Int), r]) m)
  raise c t m := { say (2, chars (c ++ t)) m with rest := ((2, chars (c ++ t)) :: m.rest.1, true) }
  failed m := m.rest.2
  lockTimed t f m := (if m.bits % 2 = 0 then .acquired else .failure, { say (3, [t, f]) m with bits := 1 })
  lock m := { say (4, []) m with bits := 1 }
  tryUnlock m := if m.bits % 2 = 0 then (-1, say (5, []) m) else (0, { say (5, []) m with bits := 0 })
  unlock m := { say (6, [(m.thread : Int), m.level]) m with bits := 0 }
  str t m := (some 1, say (7, chars t) m)
  int n m := (some n, say (8, [(n : Int)]) m)
  pair n t m := (some 2, say (9, [n, t]) m)
  parse o m := if o = 0 then (none, say (10, []) m) else (some ((o : Int) - 1, 30 + o), say (10, [(o : Int)]) m)
  alloc t s := (some (40 + t), says (11, [(t : Int)]) s)
  untrack p s := says (12, [(p : Int)]) s
  clearWeakrefs p s := says (13, [(p : Int)]) s
  typeOf p _ := p + 100
  free t p s := says (14, [(t : Int), p]) s
  decref t s := says (15, [(t : Int)]) s
/-- Each wait is interrupted, and there is no memory. -/
def wBad : World Nat Nat Nat Log := { W0 with
  fromSeconds := fun o r m => (none, say (1, [(o : Int), r]) m), lockTimed := fun t f m => (.intr, say (3, [t, f]) m), alloc := fun t s => (none, says (11, [(t : Int)]) s), pair := fun n t m => (none, say (9, [n, t]) m) }
/-- free; taken by this thread three times; by another one; taken, with an exception after the wait -/
def m0 : Mem Log := ⟨0, 0, 0, [], false⟩
def m3 : Mem Log := ⟨1, 7, 2, [], false⟩
def m1 : Mem Log := ⟨1, 7, 0, [], false⟩
def mo : Mem Log := ⟨1, 8, 0, [], false⟩
def me : Mem Log := ⟨1, 8, 0, [], true⟩
abbrev F0 : Fns Nat Nat Nat Log := fns

theorem time_wrong1 : ¬ Law { F0 with time := fun W o b m => match o with | none => (some UNSET, m) | o => parseTimeout W o b m } := fun q => absurd (q.time W0 none 0 m0) (by decide +kernel)
theorem time_wrong2 : ¬ Law { F0 with time := fun W o b m => if b = 0 ∧ o.isSome then (none, W.raise "ValueError" "can't specify a timeout for a non-blocking call" m) else parseTimeout W o b m } := fun q => absurd (q.time W0 (some 0) 0 m0) (by decide +kernel)
theorem time_wrong3 : ¬ Law { F0 with time := fun W o b m => if o = some 0 then (none, W.raise "ValueError" "timeout value must be a non-negative number" m) else parseTimeout W o b m } := fun q => absurd (q.time W0 (some 0) 1 m0) (by decide +kernel)
theorem time_wrong4 : ¬ Law { F0 with time := fun W o b m => parseTimeout { W with fromSeconds := fun o _ => W.fromSeconds o 1 } o b m } := fun q => absurd (q.time W0 (some 2000000) 1 m0) (by decide +kernel)
theorem time_wrong5 : ¬ Law { F0 with time := fun W o b m => parseTimeout { W with raise := fun _ t => W.raise "ValueError" t } o b m } := fun q => absurd (q.time W0 (some 9223372036854776807) 1 m0) (by decide +kernel)
theorem time_wrong6 : ¬ Law { F0 with time := fun W o b m => match parseTimeout W o b m with | (none, m) => (some 0, m) | r => r } := fun q => absurd (q.time wBad (some 5) 1 m0) (by decide +kernel)
theorem acquire_wrong1 : ¬ Law { F0 with acquire := fun W _ o m => lockAcquire W 1 o m } := fun q => absurd (q.acquire W0 0 none mo) (by decide +kernel)
theorem acquire_wrong2 : ¬ Law { F0 with acquire := fun W b _ m => lockAcquire W b none m } := fun q => absurd (q.acquire W0 1 (some 2000000) mo) (by decide +kernel)
theorem acquire_wrong3 : ¬ Law { F0 with acquire := fun W b o m => lockAcquire { W with lockTimed := fun t _ => W.lockTimed t 9 } b o m } := fun q => absurd (q.acquire W0 1 none mo) (by decide +kernel)
theorem acquire_wrong4 : ¬ Law { F0 with acquire := fun W b o m => match lockAcquire W b o m with | (none, m) => (some false, m) | r => r } := fun q => absurd (q.acquire wBad 1 none mo) (by decide +kernel)
theorem acquire_wrong5 : ¬ Law { F0 with acquire := fun W b o m => lockAcquire { W with failed := fun _ => false } b o m } := fun q => absurd (q.acquire W0 1 none me) (by decide +kernel)
theorem acquireLock_wrong1 : ¬ Law { F0 with acquireLock := fun W _ o m => lockAcquireLock W 1 o m } := fun q => absurd (q.acquireLock W0 0 none mo) (by decide +kernel)
theorem acquireLock_wrong2 : ¬ Law { F0 with acquireLock := fun W b _ m => lockAcquireLock W b none m } := fun q => absurd (q.acquireLock W0 1 (some 2000000) mo) (by decide +kernel)
theorem acquireLock_wrong3 : ¬ Law { F0 with acquireLock := fun W b o m => lockAcquireLock { W with lockTimed := fun t _ => W.lockTimed t 9 } b o m } := fun q => absurd (q.acquireLock W0 1 none mo) (by decide +kernel)
theorem acquireLock_wrong4 : ¬ Law { F0 with acquireLock := fun W b o m => match lockAcquireLock W b o m with | (none, m) => (some false, m) | r => r } := fun q => absurd (q.acquireLock wBad 1 none mo) (by decide +kernel)
theorem acquireLock_wrong5 : ¬ Law { F0 with acquireLock := fun W b o m => lockAcquireLock { W with failed := fun _ => false } b o m } := fun q => absurd (q.acquireLock W0 1 none me) (by decide +kernel)
theorem racquire_wrong1 : ¬ Law { F0 with racquire := fun W _ o m => rlockAcquire W 1 o m } := fun q => absurd (q.racquire W0 0 none mo) (by decide +kernel)
theorem racquire_wrong2 : ¬ Law { F0 with racquire := fun W b _ m => rlockAcquire W b none m } := fun q => absurd (q.racquire W0 1 (some 2000000) mo) (by decide +kernel)
theorem racquire_wrong3 : ¬ Law { F0 with racquire := fun W b o m => rlockAcquire { W with lockTimed := fun t _ => W.lockTimed t 9 } b o m } := fun q => absurd (q.racquire W0 1 none mo) (by decide +kernel)
theorem racquire_wrong4 : ¬ Law { F0 with racquire := fun W b o m => match rlockAcquire W b o m with | (none, m) => (some false, m) | r => r } := fun q => absurd (q.racquire wBad 1 none mo) (by decide +kernel)
theorem racquire_wrong5 : ¬ Law { F0 with racquire := fun W b o m => rlockAcquire { W with failed := fun _ => false } b o m } := fun q => absurd (q.racquire W0 1 none me) (by decide +kernel)
theorem racquire_wrong6 : ¬ Law { F0 with racquire := fun W b o m => lockAcquire W b o m } := fun q => absurd (q.racquire W0 1 none m3) (by decide +kernel)
theorem racquire_wrong7 : ¬ Law { F0 with racquire := fun W b o m => lockAcquire W b o m } := fun q => absurd (q.racquire W0 1 none m0) (by decide +kernel)
theorem racquire_wrong8 : ¬ Law { F0 with racquire := fun W b o m => if m.thread = W.ident then (some true, { m with level := m.level + 1 }) else rlockAcquire W b o m } := fun q => absurd (q.racquire W0 0 (some 2000000) m3) (by decide +kernel)
theorem release_wrong1 : ¬ Law { F0 with release := fun W m => if m.thread ≠ W.ident then (false, W.raise "RuntimeError" "release unlocked lock" m) else lockRelease W m } := fun q => absurd (q.release W0 mo) (by decide +kernel)
theorem release_wrong2 : ¬ Law { F0 with release := fun W m => (true, (W.tryUnlock m).2) } := fun q => absurd (q.release W0 m0) (by decide +kernel)
theorem release_wrong3 : ¬ Law { F0 with release := fun W m => lockRelease { W with raise := fun c _ => W.raise c "cannot release un-acquired lock" } m } := fun q => absurd (q.release W0 m0) (by decide +kernel)
theorem release_wrong4 : ¬ Law { F0 with release := fun _ m => (true, m) } := fun q => absurd (q.release W0 m1) (by decide +kernel)
theorem releaseLock_wrong1 : ¬ Law { F0 with releaseLock := fun W m => if m.thread ≠ W.ident then (false, W.raise "RuntimeError" "release unlocked lock" m) else lockReleaseLock W m } := fun q => absurd (q.releaseLock W0 mo) (by decide +kernel)
theorem releaseLock_wrong2 : ¬ Law { F0 with releaseLock := fun W m => (true, (W.tryUnlock m).2) } := fun q => absurd (q.releaseLock W0 m0) (by decide +kernel)
theorem releaseLock_wrong3 : ¬ Law { F0 with releaseLock := fun W m => lockReleaseLock { W with raise := fun c _ => W.raise c "cannot release un-acquired lock" } m } := fun q => absurd (q.releaseLock W0 m0) (by decide +kernel)
theorem releaseLock_wrong4 : ¬ Law { F0 with releaseLock := fun _ m => (true, m) } := fun q => absurd (q.releaseLock W0 m1) (by decide +kernel)
theorem enter_wrong1 : ¬ Law { F0 with enter := fun W m => lockAcquire W 0 none m } := fun q => absurd (q.enter W0 mo) (by decide +kernel)
theorem enter_wrong2 : ¬ Law { F0 with enter := fun W m => match lockAcquire W 1 none m with | (some _, m) => (some true, m) | r => r } := fun q => absurd (q.enter W0 mo) (by decide +kernel)
theorem enter_wrong3 : ¬ Law { F0 with enter := fun W m => match lockAcquire W 1 none m with | (none, m) => (some false, m) | r => r } := fun q => absurd (q.enter wBad mo) (by decide +kernel)
theorem renter_wrong1 : ¬ Law { F0 with renter := fun W m => rlockAcquire W 0 none m } := fun q => absurd (q.renter W0 mo) (by decide +kernel)
theorem renter_wrong2 : ¬ Law { F0 with renter := fun W m => match rlockAcquire W 1 none m with | (some _, m) => (some true, m) | r => r } := fun q => absurd (q.renter W0 mo) (by decide +kernel)
theorem renter_wrong3 : ¬ Law { F0 with renter := fun W m => match rlockAcquire W 1 none m with | (none, m) => (some false, m) | r => r } := fun q => absurd (q.renter wBad mo) (by decide +kernel)
theorem renter_wrong4 : ¬ Law { F0 with renter := fun W m => lockEnter W m } := fun q => absurd (q.renter W0 m3) (by decide +kernel)
theorem exit_wrong1 : ¬ Law { F0 with exit := fun W t _ _ m => if t = 0 then lockRelease W m else (false, m) } := fun q => absurd (q.exit W0 5 5 5 m1) (by decide +kernel)
theorem exit_wrong2 : ¬ Law { F0 with exit := fun W _ _ _ m => (true, (lockRelease W m).2) } := fun q => absurd (q.exit W0 0 0 0 m0) (by decide +kernel)
theorem exit_wrong3 : ¬ Law { F0 with exit := fun _ _ _ _ m => (true, m) } := fun q => absurd (q.exit W0 0 0 0 m1) (by decide +kernel)
theorem rexit_wrong1 : ¬ Law { F0 with rexit := fun W t _ _ m => if t = 0 then rlockRelease W m else (false, m) } := fun q => absurd (q.rexit W0 5 5 5 m1) (by decide +kernel)
theorem rexit_wrong2 : ¬ Law { F0 with rexit := fun W _ _ _ m => (true, (rlockRelease W m).2) } := fun q => absurd (q.rexit W0 0 0 0 mo) (by decide +kernel)
theorem rexit_wrong3 : ¬ Law { F0 with rexit := fun _ _ _ _ m => (true, m) } := fun q => absurd (q.rexit W0 0 0 0 m1) (by decide +kernel)
theorem rexit_wrong4 : ¬ Law { F0 with rexit := fun W _ _ _ m => lockRelease W m } := fun q => absurd (q.rexit W0 0 0 0 mo) (by decide +kernel)
theorem locked_wrong1 : ¬ Law { F0 with locked := fun m => decide (m.bits ≠ 0) } := fun q => absurd (q.locked ⟨2, 0, 0, [], false⟩) (by decide +kernel)
theorem locked_wrong2 : ¬ Law { F0 with locked := fun m => decide (m.thread ≠ 0) } := fun q => absurd (q.locked ⟨1, 0, 0, [], false⟩) (by decide +kernel)
theorem locked_wrong3 : ¬ Law { F0 with locked := fun _ => true } := fun q => absurd (q.locked m0) (by decide +kernel)
theorem locked_wrong4 : ¬ Law { F0 with locked := fun m => !isLocked m } := fun q => absurd (q.locked m0) (by decide +kernel)
theorem lockedLock_wrong1 : ¬ Law { F0 with lockedLock := fun m => decide (m.bits ≠ 0) } := fun q => absurd (q.lockedLock ⟨2, 0, 0, [], false⟩) (by decide +kernel)
theorem lockedLock_wrong2 : ¬ Law { F0 with lockedLock := fun m => decide (m.thread ≠ 0) } := fun q => absurd (q.lockedLock ⟨1, 0, 0, [], false⟩) (by decide +kernel)
theorem lockedLock_wrong3 : ¬ Law { F0 with lockedLock := fun _ => true } := fun q => absurd (q.lockedLock m0) (by decide +kernel)
theorem lockedLock_wrong4 : ¬ Law { F0 with lockedLock := fun m => !isLocked m } := fun q => absurd (q.lockedLock m0) (by decide +kernel)
theorem rlocked'_wrong1 : ¬ Law { F0 with rlocked' := fun m => decide (m.bits ≠ 0) } := fun q => absurd (q.rlocked' ⟨2, 0, 0, [], false⟩) (by decide +kernel)
theorem rlocked'_wrong2 : ¬ Law { F0 with rlocked' := fun m => decide (m.thread ≠ 0) } := fun q => absurd (q.rlocked' ⟨1, 0, 0, [], false⟩) (by decide +kernel)
theorem rlocked'_wrong3 : ¬ Law { F0 with rlocked' := fun _ => true } := fun q => absurd (q.rlocked' m0) (by decide +kernel)
theorem rlocked'_wrong4 : ¬ Law { F0 with rlocked' := fun m => !isLocked m } := fun q => absurd (q.rlocked' m0) (by decide +kernel)
theorem rlocked_wrong1 : ¬ Law { F0 with rlocked := fun m => decide (m.bits ≠ 0) } := fun q => absurd (q.rlocked ⟨2, 0, 0, [], false⟩) (by decide +kernel)
theorem rlocked_wrong2 : ¬ Law { F0 with rlocked := fun m => decide (m.thread ≠ 0) } := fun q => absurd (q.rlocked ⟨1, 0, 0, [], false⟩) (by decide +kernel)
theorem rlocked_wrong3 : ¬ Law { F0 with rlocked := fun _ => true } := fun q => absurd (q.rlocked m0) (by decide +kernel)
theorem rlocked_wrong4 : ¬ Law { F0 with rlocked := fun m => !isLocked m } := fun q => absurd (q.rlocked m0) (by decide +kernel)
theorem repr_wrong1 : ¬ Law { F0 with repr := fun W p n m => lockRepr W p n { m with bits := 1 - m.bits } } := fun q => absurd (q.repr W0 255 "_thread.lock" m0) (by decide +kernel)
theorem repr_wrong2 : ¬ Law { F0 with repr := fun W p _ m => lockRepr W p "lock" m } := fun q => absurd (q.repr W0 255 "_thread.lock" m0) (by decide +kernel)
theorem repr_wrong3 : ¬ Law { F0 with repr := fun W p n m => W.str (s!"<{if isLocked m then "locked" else "unlocked"} {n} object at {p}>") m } := fun q => absurd (q.repr W0 255 "_thread.lock" m0) (by decide +kernel)
theorem repr_wrong4 : ¬ Law { F0 with repr := fun W _ n m => lockRepr W 0 n m } := fun q => absurd (q.repr W0 255 "_thread.lock" m0) (by decide +kernel)
theorem atFork_wrong1 : ¬ Law { F0 with atFork := fun m => (true, m) } := fun q => absurd (q.atFork m1) (by decide +kernel)
theorem atFork_wrong2 : ¬ Law { F0 with atFork := fun m => (false, { m with bits := 0 }) } := fun q => absurd (q.atFork m1) (by decide +kernel)
theorem atFork_wrong3 : ¬ Law { F0 with atFork := fun m => (true, { m with bits := 1 }) } := fun q => absurd (q.atFork m1) (by decide +kernel)
theorem new_wrong1 : ¬ Law { F0 with new := fun W t s => match lockNew W t s with | (r, s) => (r.map fun x => (x.1, 1), s) } := fun q => absurd (q.new W0 3 ([], false)) (by decide +kernel)
theorem new_wrong2 : ¬ Law { F0 with new := fun W _ s => lockNew W 0 s } := fun q => absurd (q.new W0 3 ([], false)) (by decide +kernel)
theorem new_wrong3 : ¬ Law { F0 with new := fun W t s => match lockNew W t s with | (r, s) => (some (r.getD (0, 0)), s) } := fun q => absurd (q.new wBad 3 ([], false)) (by decide +kernel)
theorem dealloc_wrong1 : ¬ Law { F0 with dealloc := fun W p s => lockDealloc { W with clearWeakrefs := fun _ s => s } p s } := fun q => absurd (q.dealloc W0 3 ([], false)) (by decide +kernel)
theorem dealloc_wrong2 : ¬ Law { F0 with dealloc := fun W p s => W.decref (W.typeOf p s) (W.clearWeakrefs p (W.free (W.typeOf p s) p (W.untrack p s))) } := fun q => absurd (q.dealloc W0 3 ([], false)) (by decide +kernel)
theorem dealloc_wrong3 : ¬ Law { F0 with dealloc := fun W p s => lockDealloc { W with decref := fun _ s => s } p s } := fun q => absurd (q.dealloc W0 3 ([], false)) (by decide +kernel)
theorem dealloc_wrong4 : ¬ Law { F0 with dealloc := fun W p s => lockDealloc { W with untrack := fun _ s => s } p s } := fun q => absurd (q.dealloc W0 3 ([], false)) (by decide +kernel)
theorem rdealloc_wrong1 : ¬ Law { F0 with rdealloc := fun W p s => rlockDealloc { W with clearWeakrefs := fun _ s => s } p s } := fun q => absurd (q.rdealloc W0 3 ([], false)) (by decide +kernel)
theorem rdealloc_wrong2 : ¬ Law { F0 with rdealloc := fun W p s => W.decref (W.typeOf p s) (W.clearWeakrefs p (W.free (W.typeOf p s) p (W.untrack p s))) } := fun q => absurd (q.rdealloc W0 3 ([], false)) (by decide +kernel)
theorem rdealloc_wrong3 : ¬ Law { F0 with rdealloc := fun W p s => rlockDealloc { W with decref := fun _ s => s } p s } := fun q => absurd (q.rdealloc W0 3 ([], false)) (by decide +kernel)
theorem rdealloc_wrong4 : ¬ Law { F0 with rdealloc := fun W p s => rlockDealloc { W with untrack := fun _ s => s } p s } := fun q => absurd (q.rdealloc W0 3 ([], false)) (by decide +kernel)
theorem rrelease_wrong1 : ¬ Law { F0 with rrelease := fun W m => lockRelease W m } := fun q => absurd (q.rrelease W0 mo) (by decide +kernel)
theorem rrelease_wrong2 : ¬ Law { F0 with rrelease := fun W m => rlockRelease W { m with level := 0 } } := fun q => absurd (q.rrelease W0 m3) (by decide +kernel)
theorem rrelease_wrong3 : ¬ Law { F0 with rrelease := fun W m => if m.thread = W.ident ∧ m.level = 0 then (true, W.unlock m) else rlockRelease W m } := fun q => absurd (q.rrelease W0 m1) (by decide +kernel)
theorem rrelease_wrong4 : ¬ Law { F0 with rrelease := fun W m => rlockRelease { W with raise := fun c _ => W.raise c "release unlocked lock" } m } := fun q => absurd (q.rrelease W0 mo) (by decide +kernel)
theorem restore_wrong1 : ¬ Law { F0 with restore := fun W o m => match acquireRestore W o m with | (r, m) => (r, { m with level := m.level + 1 }) } := fun q => absurd (q.restore W0 4 m0) (by decide +kernel)
theorem restore_wrong2 : ¬ Law { F0 with restore := fun W o m => match acquireRestore W o m with | (r, m) => (r, { m with thread := W.ident }) } := fun q => absurd (q.restore W0 4 m0) (by decide +kernel)
theorem restore_wrong3 : ¬ Law { F0 with restore := fun W o m => acquireRestore { W with lock := id } o m } := fun q => absurd (q.restore W0 4 m0) (by decide +kernel)
theorem restore_wrong4 : ¬ Law { F0 with restore := fun W o m => (true, (acquireRestore W o m).2) } := fun q => absurd (q.restore W0 0 m0) (by decide +kernel)
theorem save_wrong1 : ¬ Law { F0 with save := fun W m => if m.thread ≠ W.ident then releaseSave W m else W.pair 1 W.ident (rlockRelease W m).2 } := fun q => absurd (q.save W0 m3) (by decide +kernel)
theorem save_wrong2 : ¬ Law { F0 with save := fun W m => releaseSave { W with ident := m.thread } m } := fun q => absurd (q.save W0 mo) (by decide +kernel)
theorem save_wrong3 : ¬ Law { F0 with save := fun W m => releaseSave { W with unlock := id } m } := fun q => absurd (q.save W0 m3) (by decide +kernel)
theorem save_wrong4 : ¬ Law { F0 with save := fun W m => releaseSave { W with pair := fun n _ => W.pair n 0 } m } := fun q => absurd (q.save W0 m3) (by decide +kernel)
theorem save_wrong5 : ¬ Law { F0 with save := fun W m => match releaseSave W m with | (none, x) => (none, { x with bits := m.bits, thread := m.thread, level := m.level }) | r => r } := fun q => absurd (q.save wBad m3) (by decide +kernel)
theorem count_wrong1 : ¬ Law { F0 with count := fun W m => W.int m.level m } := fun q => absurd (q.count W0 m3) (by decide +kernel)
theorem count_wrong2 : ¬ Law { F0 with count := fun W m => W.int (if isLocked m then m.level + 1 else 0) m } := fun q => absurd (q.count W0 mo) (by decide +kernel)
theorem count_wrong3 : ¬ Law { F0 with count := fun W m => W.int (if m.thread = W.ident then 1 else 0) m } := fun q => absurd (q.count W0 m3) (by decide +kernel)
theorem owned_wrong1 : ¬ Law { F0 with owned := fun _ m => isLocked m } := fun q => absurd (q.owned W0 mo) (by decide +kernel)
theorem owned_wrong2 : ¬ Law { F0 with owned := fun _ m => decide (m.thread ≠ 0) } := fun q => absurd (q.owned W0 mo) (by decide +kernel)
theorem owned_wrong3 : ¬ Law { F0 with owned := fun W m => decide (m.thread = W.ident ∧ m.level = 0) } := fun q => absurd (q.owned W0 m3) (by decide +kernel)
theorem rnew_wrong1 : ¬ Law { F0 with rnew := fun W t s => match rlockNew W t s with | (r, s) => (r.map fun x => (x.1, 0, 0, 1), s) } := fun q => absurd (q.rnew W0 3 ([], false)) (by decide +kernel)
theorem rnew_wrong2 : ¬ Law { F0 with rnew := fun W t s => match rlockNew W t s with | (r, s) => (r.map fun x => (x.1, 0, W.ident, 0), s) } := fun q => absurd (q.rnew W0 3 ([], false)) (by decide +kernel)
theorem rnew_wrong3 : ¬ Law { F0 with rnew := fun W t s => match rlockNew W t s with | (r, s) => (some (r.getD (0, 0, 0, 0)), s) } := fun q => absurd (q.rnew wBad 3 ([], false)) (by decide +kernel)
theorem rrepr_wrong1 : ¬ Law { F0 with rrepr := fun W p n m => rlockRepr W p n { m with level := 0 } } := fun q => absurd (q.rrepr W0 255 "_thread.RLock" m3) (by decide +kernel)
theorem rrepr_wrong2 : ¬ Law { F0 with rrepr := fun W p n m => rlockRepr W p n { m with thread := 0 } } := fun q => absurd (q.rrepr W0 255 "_thread.RLock" m3) (by decide +kernel)
theorem rrepr_wrong3 : ¬ Law { F0 with rrepr := fun W p n m => lockRepr W p n m } := fun q => absurd (q.rrepr W0 255 "_thread.RLock" m3) (by decide +kernel)
theorem rrepr_wrong4 : ¬ Law { F0 with rrepr := fun W p n m => W.str (s!"<{if isLocked m then "locked" else "unlocked"} {n} object owner={m.thread} count={m.level + 1} at {pointer p}>") m } := fun q => absurd (q.rrepr W0 255 "_thread.RLock" m0) (by decide +kernel)
theorem ratFork_wrong1 : ¬ Law { F0 with ratFork := fun m => (true, { m with bits := 0 }) } := fun q => absurd (q.ratFork m3) (by decide +kernel)
theorem ratFork_wrong2 : ¬ Law { F0 with ratFork := fun m => (true, { m with bits := 0, thread := 0 }) } := fun q => absurd (q.ratFork m3) (by decide +kernel)
theorem ratFork_wrong3 : ¬ Law { F0 with ratFork := fun m => (true, m) } := fun q => absurd (q.ratFork m3) (by decide +kernel)

end PyLean.CoreLibs.Tlk
