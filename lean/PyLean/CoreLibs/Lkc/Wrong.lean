import PyLean.CoreLibs.Lkc.Proofs

/-! Wrong functions that the laws for the locks refute. -/

namespace PyLean.CoreLibs.Lkc
open PyLean.CoreLibs.Loop
set_option maxRecDepth 40000

abbrev L1 := List Call
/-- A world that writes down the calls; `move` is what the other threads do before one. -/
def w (ans : Call → L1 → Ans) (move : Call → M L1 → M L1) : World L1 := ⟨fun c m => (ans c m.rest, { move c m with rest := c :: m.rest })⟩
def good (c : Call) : Ans := match c with
  | .clock => { r := 1000 } | .deadlineGet _ => { r := 500 } | .park .. => { a := 1 } | .unpark => { r := 1, a := 500, b := 1 } | .ident => { r := 7 }
  | _ => {}
def still (_ : Call) (m : M L1) : M L1 := m
def W0 : World L1 := w (fun c _ => good c) still
def isPark : Call → Bool | .park .. => true | _ => false
def isWait : Call → Bool | .semaWait _ => true | _ => false
def isWake : Call → Bool | .semaWakeup _ => true | _ => false
def isFatal : Call → Bool | .fatal _ => true | _ => false
def isLoad : Call → Bool | .load => true | _ => false
def isStore : Call → Bool | .store _ => true | _ => false
def but (p : Call → Bool) (a : Ans) (move : Call → M L1 → M L1 := still) : World L1 := w (fun c _ => if p c then a else good c) move
/-- Before the calls of this kind that come after a park or a wait the state is changed. -/
def later (p : Call → Bool) (n : Nat) (f : M L1 → M L1) (c : Call) (m : M L1) : M L1 := if p c && decide (n ≤ (m.rest.filter fun c => isPark c || isWait c).length) then f m else m
def without (W : World L1) (p : Call → Bool) : World L1 := ⟨fun c m => if p c then ({}, m) else W.ask c m⟩
def alter (W : World L1) (g : Call → Call) : World L1 := ⟨fun c => W.ask (g c)⟩
def deaf (W : World L1) (p : Call → Bool) (a : Ans) : World L1 := ⟨fun c m => if p c then (a, (W.ask c m).2) else W.ask c m⟩
def m0 : M L1 := ⟨⟨true, false⟩, 0, ⟨false, false, 2⟩, ⟨true, 3⟩, [0, 0, 0, 2], 7, 1, 4, []⟩
def fl0 : Flags := ⟨true, false, false, false⟩
abbrev F0 : Fns L1 := fns
/-- The lock is free after one park. -/
def freeing (a : Ans) : World L1 := but isPark a (later isLoad 1 fun m => { m with bits := ⟨false, true⟩ })
/-- The first wait for the semaphore is interrupted, and then the lock is free. -/
def waking : World L1 := w (fun c l => if isWait c && (l.filter isWait).isEmpty then { r := -3 } else good c) (later (fun c => !isWait c) 2 fun m => { m with raw := ⟨false, 3⟩ })

/-- Two functions with fuel that have the same law agree, when the law leaves one result. -/
theorem same {α : Type} {f g : Nat → Option α} {P : α → Prop} (hf : ∀ r, (∃ n, f n = some r) ↔ P r) (hg : ∀ r, (∃ n, g n = some r) ↔ P r) (det : ∀ a b, P a → P b → a = b) (n : Nat) (h : (f n).isSome = true ∧ (g n).isSome = true) : f n = g n := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  rw [ha, hb, det a b ((hf a).1 ⟨n, ha⟩) ((hg b).1 ⟨n, hb⟩)]
theorem image {α β : Type} {P : α → Prop} (det : ∀ a b, P a → P b → a = b) (g : α → β) (a b : β) (x : ∃ q, P q ∧ a = g q) (y : ∃ q, P q ∧ b = g q) : a = b := by
  obtain ⟨p, hp, rfl⟩ := x; obtain ⟨q, hq, rfl⟩ := y; rw [det p q hp hq]
theorem branch {c : Prop} [Decidable c] {P Q P' Q' G : Prop} (x : if c then P else Q) (y : if c then P' else Q') (h : P → P' → G) (k : Q → Q' → G) : G := by
  by_cases z : c
  · simp only [z, if_true] at x y; exact h x y
  · simp only [z, if_false] at x y; exact k x y
theorem lock_det {S : Type} {W : World S} {t : Int} {fl : Flags} {m : M S} (a b : Int × M S) (x : LockSays W t fl m a) (y : LockSays W t fl m b) : a = b := by
  unfold LockSays at x y
  exact branch x y (fun x y => x.trans y.symm) fun x y => branch x y (fun x y => x.trans y.symm) fun x y => runs_det x y
theorem rec_det {S : Type} {W : World S} {t : Int} {fl : Flags} {m : M S} (a b : Int × M S) (x : RecLockSays W t fl m a) (y : RecLockSays W t fl m b) : a = b := by
  unfold RecLockSays at x y
  exact branch x y (fun x y => x.trans y.symm) fun x y => image lock_det _ a b x y

theorem yield_wrong1 : ¬ Law { F0 with yield := fun W m => m } := fun q => absurd (q.yield W0 m0) (by decide +kernel)
theorem yield_wrong2 : ¬ Law { F0 with yield := fun W m => W.act .yield (W.act .yield m) } := fun q => absurd (q.yield W0 m0) (by decide +kernel)
theorem yield_wrong3 : ¬ Law { F0 with yield := fun W m => W.act .load (W.act .yield m) } := fun q => absurd (q.yield W0 m0) (by decide +kernel)
theorem lockTimed_wrong1 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed (deaf W isPark {}) n t fl m } := fun q => absurd (same (q.lockTimed (freeing { a := 1 }) (-1) fl0 m0) (law.lockTimed (freeing { a := 1 }) (-1) fl0 m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong2 : ¬ Law { F0 with lockTimed := fun W n t fl m => if t = 0 then some (0, (loadBits W m).2) else Lkc.lockTimed W n t fl m } := fun q => absurd (same (q.lockTimed W0 0 fl0 { m0 with bits := ⟨false, false⟩ }) (law.lockTimed W0 0 fl0 { m0 with bits := ⟨false, false⟩ }) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong3 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed W n (if t = 0 then -1 else t) fl m } := fun q => absurd (same (q.lockTimed W0 0 fl0 m0) (law.lockTimed W0 0 fl0 m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong4 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed W n t { fl with python := false } m } := fun q => absurd (same (q.lockTimed (but (fun c => c = .finalizing) { r := 1 }) 5 ⟨true, true, false, true⟩ m0) (law.lockTimed (but (fun c => c = .finalizing) { r := 1 }) 5 ⟨true, true, false, true⟩ m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong5 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed W n t { fl with signals := false } m } := fun q => absurd (same (q.lockTimed (w (fun c _ => if isPark c then { r := -3 } else if c = .pendingCalls then { r := -1 } else good c) still) 5 ⟨true, true, true, false⟩ m0) (law.lockTimed (w (fun c _ => if isPark c then { r := -3 } else if c = .pendingCalls then { r := -1 } else good c) still) 5 ⟨true, true, true, false⟩ m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong6 : ¬ Law { F0 with lockTimed := fun W n t fl m => (Lkc.lockTimed W n t fl m).map fun r => (1, r.2) } := fun q => absurd (same (q.lockTimed (but isPark { r := -2 }) 5 fl0 m0) (law.lockTimed (but isPark { r := -2 }) 5 fl0 m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong7 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed (alter W fun c => match c with | .park e t (some f) d => .park e t (some (f - 1000000)) d | c => c) n t fl m } := fun q => absurd (same (q.lockTimed W0 5 fl0 m0) (law.lockTimed W0 5 fl0 m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong8 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed W n t { fl with detach := false } m } := fun q => absurd (same (q.lockTimed W0 5 fl0 m0) (law.lockTimed W0 5 fl0 m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lockTimed_wrong9 : ¬ Law { F0 with lockTimed := fun W n t fl m => Lkc.lockTimed (without W fun c => c = .deadlineGet 1005) n t fl m } := fun q => absurd (same (q.lockTimed (freeing { r := -1 }) 5 fl0 m0) (law.lockTimed (freeing { r := -1 }) 5 fl0 m0) (lock_det) 12 (by decide +kernel)) (by decide +kernel)
theorem unpark_wrong1 : ¬ Law { F0 with unpark := fun W e x m => mutexUnpark (deaf W (fun c => c = .clock) {}) e x m } := fun q => absurd (q.unpark W0 (some 500) 1 m0) (by decide +kernel)
theorem unpark_wrong2 : ¬ Law { F0 with unpark := fun W e x m => mutexUnpark W e 0 m } := fun q => absurd (q.unpark W0 (some 500) 1 m0) (by decide +kernel)
theorem unpark_wrong3 : ¬ Law { F0 with unpark := fun W e x m => mutexUnpark W (e.map (· - 1)) x m } := fun q => absurd (q.unpark W0 (some 1000) 1 m0) (by decide +kernel)
theorem unpark_wrong4 : ¬ Law { F0 with unpark := fun W e x m => (none, W.act (.store 0) m) } := fun q => absurd (q.unpark W0 none 0 m0) (by decide +kernel)
theorem tryUnlock_wrong1 : ¬ Law { F0 with tryUnlock := fun W n m => (Lkc.tryUnlock W n m).map fun r => (0, r.2) } := fun q => absurd (same (q.tryUnlock W0 { m0 with bits := ⟨false, false⟩ }) (law.tryUnlock W0 { m0 with bits := ⟨false, false⟩ }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem tryUnlock_wrong2 : ¬ Law { F0 with tryUnlock := fun W n m => some (0, { (loadBits W m).2 with bits := ⟨false, false⟩ }) } := fun q => absurd (same (q.tryUnlock W0 { m0 with bits := ⟨true, true⟩ }) (law.tryUnlock W0 { m0 with bits := ⟨true, true⟩ }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem tryUnlock_wrong3 : ¬ Law { F0 with tryUnlock := fun W n m => Lkc.tryUnlock (deaf W (fun c => c = .unpark) {}) n m } := fun q => absurd (same (q.tryUnlock W0 { m0 with bits := ⟨true, true⟩ }) (law.tryUnlock W0 { m0 with bits := ⟨true, true⟩ }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem tryUnlock_wrong4 : ¬ Law { F0 with tryUnlock := fun W n m => some (0, (loadBits W m).2) } := fun q => absurd (same (q.tryUnlock W0 m0) (law.tryUnlock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem lock_wrong1 : ¬ Law { F0 with lock := fun W n m => (Lkc.lockTimed W n 0 fl0 m).map (·.2) } := fun q => absurd (same (q.lock (freeing {}) m0) (law.lock (freeing {}) m0) (image lock_det _) 12 (by decide +kernel)) (by decide +kernel)
theorem lock_wrong2 : ¬ Law { F0 with lock := fun W n m => (Lkc.lockTimed W n (-1) { fl0 with detach := false } m).map (·.2) } := fun q => absurd (same (q.lock W0 m0) (law.lock W0 m0) (image lock_det _) 12 (by decide +kernel)) (by decide +kernel)
theorem lock_wrong3 : ¬ Law { F0 with lock := fun W n m => (Lkc.lockTimed W n (-1) { fl0 with python := true } m).map (·.2) } := fun q => absurd (same (q.lock W0 m0) (law.lock W0 m0) (image lock_det _) 12 (by decide +kernel)) (by decide +kernel)
theorem unlock_wrong1 : ¬ Law { F0 with unlock := fun W n m => (Lkc.tryUnlock W n m).map fun r => (some (), r.2) } := fun q => absurd (same (q.unlock W0 { m0 with bits := ⟨false, false⟩ }) (law.unlock W0 { m0 with bits := ⟨false, false⟩ }) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem unlock_wrong2 : ¬ Law { F0 with unlock := fun W n m => Lkc.unlock (alter W fun c => match c with | .fatal _ => .fatal "unlocking a lock that is not locked" | c => c) n m } := fun q => absurd (same (q.unlock W0 { m0 with bits := ⟨false, true⟩ }) (law.unlock W0 { m0 with bits := ⟨false, true⟩ }) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem unlock_wrong3 : ¬ Law { F0 with unlock := fun W n m => some (some (), m) } := fun q => absurd (same (q.unlock W0 m0) (law.unlock W0 m0) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem isLocked_wrong1 : ¬ Law { F0 with isLocked := fun m => 0 } := fun q => absurd (q.isLocked m0) (by decide +kernel)
theorem isLocked_wrong2 : ¬ Law { F0 with isLocked := fun m => m.bits.word } := fun q => absurd (q.isLocked { m0 with bits := ⟨true, true⟩ }) (by decide +kernel)
theorem isLocked_wrong3 : ¬ Law { F0 with isLocked := fun m => if m.bits.parked then 1 else Lkc.isLocked m } := fun q => absurd (q.isLocked { m0 with bits := ⟨false, true⟩ }) (by decide +kernel)
theorem rawLock_wrong1 : ¬ Law { F0 with rawLock := fun W n me m => Lkc.rawLock (without W fun c => c = .semaDestroy) n me m } := fun q => absurd (same (q.rawLock waking 1 m0) (law.rawLock waking 1 m0) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem rawLock_wrong2 : ¬ Law { F0 with rawLock := fun W n me m => Lkc.rawLock W n (me + 1) m } := fun q => absurd (same (q.rawLock waking 1 m0) (law.rawLock waking 1 m0) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem rawLock_wrong3 : ¬ Law { F0 with rawLock := fun W n me m => Lkc.rawLock (alter W fun c => match c with | .semaWait _ => .semaWait 1000 | c => c) n me m } := fun q => absurd (same (q.rawLock waking 1 m0) (law.rawLock waking 1 m0) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
/-- The exchange comes first, and next is stored after it. -/
def rawLate (W : World L1) (n me : Nat) (m : M L1) : Option (M L1) := Lkc.rawLock ⟨fun c k => match c with
  | .cas _ _ => let old := k.nexts.getD me 0; let r := W.ask c { k with nexts := m.nexts }; (r.1, { r.2 with nexts := r.2.nexts.set me old })
  | c => W.ask c k⟩ n me m
/-- Another thread reads the next of the waiter 1 when it is in the list: here at the exchange itself. -/
def looking : World L1 := w (fun c _ => good c) fun c m => later (fun c => !isWait c) 1 (fun m => { m with raw := ⟨false, 3⟩ }) c (match c with | .cas _ _ => { m with level := m.nexts.getD 1 0 } | _ => m)
theorem rawLock_wrong5 : ¬ Law { F0 with rawLock := rawLate } := fun q => absurd (same (q.rawLock looking 1 { m0 with raw := ⟨true, 3⟩ }) (law.rawLock looking 1 { m0 with raw := ⟨true, 3⟩ }) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem rawLock_wrong6 : ¬ Law { F0 with rawLock := fun W n me m => (Lkc.rawLock W n me m).map fun r => { r with nexts := m.nexts } } := fun q => absurd (same (q.rawLock waking 1 m0) (law.rawLock waking 1 m0) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem rawLock_wrong4 : ¬ Law { F0 with rawLock := fun W n me m => Lkc.rawLock ⟨fun c m => if isWait c then ({}, { (W.ask c m).2 with raw := ⟨false, 3⟩ }) else W.ask c m⟩ n me m } := fun q => absurd (same (q.rawLock waking 1 m0) (law.rawLock waking 1 m0) (image (fun _ _ => runs_det) _) 12 (by decide +kernel)) (by decide +kernel)
theorem rawUnlock_wrong1 : ¬ Law { F0 with rawUnlock := fun W n m => Lkc.rawUnlock (without W isWake) n m } := fun q => absurd (same (q.rawUnlock W0 m0) (law.rawUnlock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem rawUnlock_wrong2 : ¬ Law { F0 with rawUnlock := fun W n m => (Lkc.rawUnlock W n { m with nexts := [] }).map fun r => (r.1, { r.2 with nexts := m.nexts }) } := fun q => absurd (same (q.rawUnlock W0 m0) (law.rawUnlock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem rawUnlock_wrong3 : ¬ Law { F0 with rawUnlock := fun W n m => (Lkc.rawUnlock W n m).map fun r => (some (), r.2) } := fun q => absurd (same (q.rawUnlock W0 { m0 with raw := ⟨false, 0⟩ }) (law.rawUnlock W0 { m0 with raw := ⟨false, 0⟩ }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem rawUnlock_wrong4 : ¬ Law { F0 with rawUnlock := fun W n m => (Lkc.rawUnlock W n m).map fun r => (r.1, { r.2 with raw := ⟨true, r.2.raw.head⟩ }) } := fun q => absurd (same (q.rawUnlock W0 m0) (law.rawUnlock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem isSet_wrong1 : ¬ Law { F0 with isSet := fun W m => (let r := loadByte W m; (if r.1 ≠ 0 then 1 else 0, r.2)) } := fun q => absurd (q.isSet W0 { m0 with byte := 2 }) (by decide +kernel)
theorem isSet_wrong2 : ¬ Law { F0 with isSet := fun W m => (if m.byte = 1 then 1 else 0, m) } := fun q => absurd (q.isSet W0 { m0 with byte := 1 }) (by decide +kernel)
theorem isSet_wrong3 : ¬ Law { F0 with isSet := fun W m => (0, (loadByte W m).2) } := fun q => absurd (q.isSet W0 { m0 with byte := 1 }) (by decide +kernel)
theorem notify_wrong1 : ¬ Law { F0 with notify := fun W m => eventNotify (without W fun c => c = .unparkAll) m } := fun q => absurd (q.notify W0 { m0 with byte := 2 }) (by decide +kernel)
theorem notify_wrong2 : ¬ Law { F0 with notify := fun W m => { eventNotify W m with byte := m.byte } } := fun q => absurd (q.notify W0 m0) (by decide +kernel)
theorem notify_wrong3 : ¬ Law { F0 with notify := fun W m => W.act .unparkAll (eventNotify W m) } := fun q => absurd (q.notify W0 m0) (by decide +kernel)
theorem waitTimed_wrong1 : ¬ Law { F0 with waitTimed := fun W n t d m => (eventWaitTimed W n t d m).map fun r => (1, r.2) } := fun q => absurd (same (q.waitTimed W0 5 true m0) (law.waitTimed W0 5 true m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem waitTimed_wrong2 : ¬ Law { F0 with waitTimed := fun W n t d m => eventWaitTimed W n t false m } := fun q => absurd (same (q.waitTimed W0 5 true m0) (law.waitTimed W0 5 true m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem waitTimed_wrong3 : ¬ Law { F0 with waitTimed := fun W n t d m => eventWaitTimed W n (-1) d m } := fun q => absurd (same (q.waitTimed W0 5 true m0) (law.waitTimed W0 5 true m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem waitTimed_wrong4 : ¬ Law { F0 with waitTimed := fun W n t d m => some (0, (loadByte W m).2) } := fun q => absurd (same (q.waitTimed W0 5 true { m0 with byte := 2 }) (law.waitTimed W0 5 true { m0 with byte := 2 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wait_wrong1 : ¬ Law { F0 with wait := fun W n m => (eventWaitTimed W n (-1) true m).map (·.2) } := fun q => absurd (same (q.wait (but isPark {} (later isLoad 2 fun m => { m with byte := 1 })) m0) (law.wait (but isPark {} (later isLoad 2 fun m => { m with byte := 1 })) m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wait_wrong2 : ¬ Law { F0 with wait := fun W n m => eventWait (alter W fun c => match c with | .park e _ f d => .park e 1000 f d | c => c) n m } := fun q => absurd (same (q.wait (but isPark {} (later isLoad 2 fun m => { m with byte := 1 })) m0) (law.wait (but isPark {} (later isLoad 2 fun m => { m with byte := 1 })) m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wait_wrong3 : ¬ Law { F0 with wait := fun W n m => some { m with byte := 1 } } := fun q => absurd (same (q.wait (but isPark {} (later isLoad 2 fun m => { m with byte := 1 })) m0) (law.wait (but isPark {} (later isLoad 2 fun m => { m with byte := 1 })) m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem unlockOnce_wrong1 : ¬ Law { F0 with unlockOnce := fun W r m => (let q := Lkc.unlockOnce W r m; (q.1, { q.2 with byte := 4 })) } := fun q => absurd (q.unlockOnce W0 (-1) m0) (by decide +kernel)
theorem unlockOnce_wrong2 : ¬ Law { F0 with unlockOnce := fun W r m => Lkc.unlockOnce (without W fun c => c = .unparkAll) r m } := fun q => absurd (q.unlockOnce W0 0 { m0 with byte := 3 }) (by decide +kernel)
theorem unlockOnce_wrong3 : ¬ Law { F0 with unlockOnce := fun W r m => (some r, (Lkc.unlockOnce W r m).2) } := fun q => absurd (q.unlockOnce W0 1 m0) (by decide +kernel)
theorem unlockOnce_wrong4 : ¬ Law { F0 with unlockOnce := fun W r m => (some 0, (Lkc.unlockOnce W r m).2) } := fun q => absurd (q.unlockOnce W0 (-1) m0) (by decide +kernel)
theorem once_wrong1 : ¬ Law { F0 with once := fun W n x m => onceSlow W n x { m with byte := 0 } } := fun q => absurd (same (q.once W0 5 { m0 with byte := 4 }) (law.once W0 5 { m0 with byte := 4 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem once_wrong2 : ¬ Law { F0 with once := fun W n x m => (onceSlow W n x m).map fun r => (some 0, r.2) } := fun q => absurd (same (q.once (but (fun c => c = .once 5) { r := -1 }) 5 m0) (law.once (but (fun c => c = .once 5) { r := -1 }) 5 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem once_wrong3 : ¬ Law { F0 with once := fun W n x m => some (some 0, (loadByte W m).2) } := fun q => absurd (same (q.once (but isPark {} (later isLoad 1 fun m => { m with byte := 4 })) 5 { m0 with byte := 1 }) (law.once (but isPark {} (later isLoad 1 fun m => { m with byte := 4 })) 5 { m0 with byte := 1 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem once_wrong4 : ¬ Law { F0 with once := fun W n x m => onceSlow (alter W fun c => match c with | .park e t f _ => .park e t f false | c => c) n x m } := fun q => absurd (same (q.once (but isPark {} (later isLoad 1 fun m => { m with byte := 4 })) 5 { m0 with byte := 1 }) (law.once (but isPark {} (later isLoad 1 fun m => { m with byte := 4 })) 5 { m0 with byte := 1 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem once_wrong5 : ¬ Law { F0 with once := fun W n _ m => onceSlow W n 0 m } := fun q => absurd (same (q.once W0 5 m0) (law.once W0 5 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem ownedBy_wrong1 : ¬ Law { F0 with ownedBy := fun W i m => (1, (Lkc.ownedBy W i m).2) } := fun q => absurd (q.ownedBy W0 8 m0) (by decide +kernel)
theorem ownedBy_wrong2 : ¬ Law { F0 with ownedBy := fun W i m => (1 - (Lkc.ownedBy W i m).1, (Lkc.ownedBy W i m).2) } := fun q => absurd (q.ownedBy W0 7 m0) (by decide +kernel)
theorem ownedBy_wrong3 : ¬ Law { F0 with ownedBy := fun W i m => (if m.thread = i then 1 else 0, m) } := fun q => absurd (q.ownedBy W0 7 m0) (by decide +kernel)
theorem recIsLocked_wrong1 : ¬ Law { F0 with recIsLocked := fun W m => (1, (Lkc.recIsLocked W m).2) } := fun q => absurd (q.recIsLocked W0 { m0 with thread := 8 }) (by decide +kernel)
theorem recIsLocked_wrong2 : ¬ Law { F0 with recIsLocked := fun W m => (Lkc.isLocked m, (Lkc.recIsLocked W m).2) } := fun q => absurd (q.recIsLocked W0 { m0 with thread := 8 }) (by decide +kernel)
theorem recIsLocked_wrong3 : ¬ Law { F0 with recIsLocked := fun W m => Lkc.ownedBy W m.thread m } := fun q => absurd (q.recIsLocked W0 m0) (by decide +kernel)
theorem recLock_wrong1 : ¬ Law { F0 with recLock := fun W m => { Lkc.recLock W m with level := m.level } } := fun q => absurd (q.recLock W0 m0) (by decide +kernel)
theorem recLock_wrong2 : ¬ Law { F0 with recLock := fun W m => { Lkc.recLock W m with thread := m.thread } } := fun q => absurd (q.recLock W0 { m0 with thread := 0 }) (by decide +kernel)
theorem recLock_wrong3 : ¬ Law { F0 with recLock := fun W m => Lkc.recLock (without W fun c => c = .mutexLock) m } := fun q => absurd (q.recLock W0 { m0 with thread := 0 }) (by decide +kernel)
theorem recLock_wrong4 : ¬ Law { F0 with recLock := fun W m => { Lkc.recLock W m with level := m.level + 1 } } := fun q => absurd (q.recLock W0 { m0 with level := 2 ^ 64 - 1 }) (by decide +kernel)
theorem recLockTimed_wrong1 : ¬ Law { F0 with recLockTimed := fun W n t fl m => (Lkc.recLockTimed W n t fl m).map fun r => (r.1, storeThread W 7 r.2) } := fun q => absurd (same (q.recLockTimed W0 0 fl0 { m0 with thread := 0 }) (law.recLockTimed W0 0 fl0 { m0 with thread := 0 }) (rec_det) 12 (by decide +kernel)) (by decide +kernel)
theorem recLockTimed_wrong2 : ¬ Law { F0 with recLockTimed := fun W n t fl m => (Lkc.recLockTimed W n t fl m).map fun r => (r.1, { r.2 with level := m.level }) } := fun q => absurd (same (q.recLockTimed W0 0 fl0 m0) (law.recLockTimed W0 0 fl0 m0) (rec_det) 12 (by decide +kernel)) (by decide +kernel)
theorem recLockTimed_wrong3 : ¬ Law { F0 with recLockTimed := fun W n t fl m => Lkc.recLockTimed W n (-1) fl m } := fun q => absurd (same (q.recLockTimed W0 0 fl0 { m0 with thread := 0 }) (law.recLockTimed W0 0 fl0 { m0 with thread := 0 }) (rec_det) 12 (by decide +kernel)) (by decide +kernel)
theorem recLockTimed_wrong4 : ¬ Law { F0 with recLockTimed := fun W n t fl m => (Lkc.recLockTimed W n t fl m).map fun r => (r.1, { r.2 with thread := 0 }) } := fun q => absurd (same (q.recLockTimed W0 5 fl0 { m0 with thread := 0 }) (law.recLockTimed W0 5 fl0 { m0 with thread := 0 }) (rec_det) 12 (by decide +kernel)) (by decide +kernel)
theorem recTryUnlock_wrong1 : ¬ Law { F0 with recTryUnlock := fun W m => Lkc.recTryUnlock W { m with level := 0 } } := fun q => absurd (q.recTryUnlock W0 m0) (by decide +kernel)
theorem recTryUnlock_wrong2 : ¬ Law { F0 with recTryUnlock := fun W m => (0, (Lkc.recTryUnlock W m).2) } := fun q => absurd (q.recTryUnlock W0 { m0 with thread := 8 }) (by decide +kernel)
theorem recTryUnlock_wrong3 : ¬ Law { F0 with recTryUnlock := fun W m => Lkc.recTryUnlock (without W fun c => c = .mutexUnlock) m } := fun q => absurd (q.recTryUnlock W0 { m0 with level := 0 }) (by decide +kernel)
theorem recTryUnlock_wrong4 : ¬ Law { F0 with recTryUnlock := fun W m => (let r := Lkc.recTryUnlock W m; (r.1, { r.2 with thread := m.thread })) } := fun q => absurd (q.recTryUnlock W0 { m0 with level := 0 }) (by decide +kernel)
theorem recUnlock_wrong1 : ¬ Law { F0 with recUnlock := fun W m => (some (), (Lkc.recTryUnlock W m).2) } := fun q => absurd (q.recUnlock W0 { m0 with thread := 8 }) (by decide +kernel)
theorem recUnlock_wrong2 : ¬ Law { F0 with recUnlock := fun W m => Lkc.recUnlock (without W isFatal) m } := fun q => absurd (q.recUnlock W0 { m0 with thread := 8 }) (by decide +kernel)
theorem recUnlock_wrong3 : ¬ Law { F0 with recUnlock := fun W m => (some (), m) } := fun q => absurd (q.recUnlock W0 m0) (by decide +kernel)
theorem recAtFork_wrong1 : ¬ Law { F0 with recAtFork := fun W o m => Lkc.recAtFork W 0 m } := fun q => absurd (q.recAtFork W0 1 m0) (by decide +kernel)
theorem recAtFork_wrong2 : ¬ Law { F0 with recAtFork := fun W o m => { Lkc.recAtFork W o m with level := 0 } } := fun q => absurd (q.recAtFork W0 1 m0) (by decide +kernel)
theorem recAtFork_wrong3 : ¬ Law { F0 with recAtFork := fun W o m => { Lkc.recAtFork W o m with thread := m.thread } } := fun q => absurd (q.recAtFork W0 1 { m0 with thread := 9 }) (by decide +kernel)
theorem recAtFork_wrong4 : ¬ Law { F0 with recAtFork := fun W o m => { Lkc.recAtFork W o m with level := m.level } } := fun q => absurd (q.recAtFork W0 0 m0) (by decide +kernel)
theorem setParked_wrong1 : ¬ Law { F0 with setParked := fun W b m => setParkedAndWait (without W isPark) b m } := fun q => absurd (q.setParked W0 ⟨false, false, 2⟩ m0) (by decide +kernel)
theorem setParked_wrong2 : ¬ Law { F0 with setParked := fun W b m => setParkedAndWait (alter W fun c => match c with | .park e t f d => .park (e - 2) t f d | c => c) b m } := fun q => absurd (q.setParked W0 ⟨false, false, 2⟩ m0) (by decide +kernel)
theorem setParked_wrong3 : ¬ Law { F0 with setParked := fun W b m => (b, (setParkedAndWait W b m).2) } := fun q => absurd (q.setParked W0 ⟨false, false, 2⟩ m0) (by decide +kernel)
theorem readerCount_wrong1 : ¬ Law { F0 with readerCount := fun b => b } := fun q => absurd (q.readerCount (⟨true, true, 3⟩ : RW)) (by decide +kernel)
theorem readerCount_wrong2 : ¬ Law { F0 with readerCount := fun b => b >>> 1 } := fun q => absurd (q.readerCount (⟨true, true, 3⟩ : RW)) (by decide +kernel)
theorem readerCount_wrong3 : ¬ Law { F0 with readerCount := fun b => b % 4 } := fun q => absurd (q.readerCount (⟨true, true, 5⟩ : RW)) (by decide +kernel)
theorem rlock_wrong1 : ¬ Law { F0 with rlock := fun W n m => some { (loadRW W m).2 with rw := ⟨false, true, 3⟩ } } := fun q => absurd (same (q.rlock (but isPark {} (later isLoad 1 fun m => { m with rw := ⟨false, false, 0⟩ })) { m0 with rw := ⟨false, true, 2⟩ }) (law.rlock (but isPark {} (later isLoad 1 fun m => { m with rw := ⟨false, false, 0⟩ })) { m0 with rw := ⟨false, true, 2⟩ }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem rlock_wrong2 : ¬ Law { F0 with rlock := fun W n m => (Lkc.rlock W n m).map fun r => { r with rw := m.rw } } := fun q => absurd (same (q.rlock W0 m0) (law.rlock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem rlock_wrong3 : ¬ Law { F0 with rlock := fun W n m => (Lkc.rlock W n m).map fun r => { r with rw := ⟨true, false, 2⟩ } } := fun q => absurd (same (q.rlock W0 m0) (law.rlock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wlock_wrong1 : ¬ Law { F0 with wlock := fun W n m => some { (loadRW W m).2 with rw := ⟨true, false, 2⟩ } } := fun q => absurd (same (q.wlock (but isPark {} (later isLoad 1 fun m => { m with rw := ⟨false, true, 0⟩ })) m0) (law.wlock (but isPark {} (later isLoad 1 fun m => { m with rw := ⟨false, true, 0⟩ })) m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wlock_wrong2 : ¬ Law { F0 with wlock := fun W n m => (Lkc.wlock W n m).map fun r => { r with rw := ⟨true, false, 0⟩ } } := fun q => absurd (same (q.wlock (but isPark {} (later isLoad 1 fun m => { m with rw := ⟨false, true, 0⟩ })) m0) (law.wlock (but isPark {} (later isLoad 1 fun m => { m with rw := ⟨false, true, 0⟩ })) m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wlock_wrong3 : ¬ Law { F0 with wlock := fun W n m => (Lkc.wlock W n m).map fun r => { r with rw := ⟨false, false, 1⟩ } } := fun q => absurd (same (q.wlock W0 { m0 with rw := ⟨false, false, 0⟩ }) (law.wlock W0 { m0 with rw := ⟨false, false, 0⟩ }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem wunlock_wrong1 : ¬ Law { F0 with wunlock := fun W m => { Lkc.wunlock W m with rw := ⟨false, true, 0⟩ } } := fun q => absurd (q.wunlock W0 { m0 with rw := ⟨true, true, 0⟩ }) (by decide +kernel)
theorem wunlock_wrong2 : ¬ Law { F0 with wunlock := fun W m => Lkc.wunlock (without W fun c => c = .unparkAll) m } := fun q => absurd (q.wunlock W0 { m0 with rw := ⟨true, true, 0⟩ }) (by decide +kernel)
theorem wunlock_wrong3 : ¬ Law { F0 with wunlock := fun W m => W.act .unparkAll (Lkc.wunlock W m) } := fun q => absurd (q.wunlock W0 { m0 with rw := ⟨true, false, 0⟩ }) (by decide +kernel)
theorem seqLock_wrong1 : ¬ Law { F0 with seqLock := fun W n m => Lkc.seqLock ⟨fun c m => if c = .yield then ({}, { m with seq := 6 }) else W.ask c m⟩ n m } := fun q => absurd (same (q.seqLock (w (fun c _ => good c) fun c m => if c = .yield then { m with seq := 6 } else m) { m0 with seq := 5 }) (law.seqLock (w (fun c _ => good c) fun c m => if c = .yield then { m with seq := 6 } else m) { m0 with seq := 5 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem seqLock_wrong2 : ¬ Law { F0 with seqLock := fun W n m => (Lkc.seqLock W n m).map fun r => { r with seq := r.seq + 1 } } := fun q => absurd (same (q.seqLock W0 m0) (law.seqLock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem seqLock_wrong3 : ¬ Law { F0 with seqLock := fun W n m => Lkc.seqLock (without W fun c => c = .fenceRelease) n m } := fun q => absurd (same (q.seqLock W0 m0) (law.seqLock W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem seqAbandon_wrong1 : ¬ Law { F0 with seqAbandon := fun W m => Lkc.seqUnlock W m } := fun q => absurd (q.seqAbandon W0 m0) (by decide +kernel)
theorem seqAbandon_wrong2 : ¬ Law { F0 with seqAbandon := fun W m => Lkc.seqAbandon (without W isStore) m } := fun q => absurd (q.seqAbandon W0 m0) (by decide +kernel)
theorem seqAbandon_wrong3 : ¬ Law { F0 with seqAbandon := fun W m => (loadSeq W m).2 } := fun q => absurd (q.seqAbandon W0 m0) (by decide +kernel)
theorem seqUnlock_wrong1 : ¬ Law { F0 with seqUnlock := fun W m => Lkc.seqAbandon W m } := fun q => absurd (q.seqUnlock W0 m0) (by decide +kernel)
theorem seqUnlock_wrong2 : ¬ Law { F0 with seqUnlock := fun W m => storeSeq W ((loadSeq W m).1 + 2) (loadSeq W m).2 } := fun q => absurd (q.seqUnlock W0 m0) (by decide +kernel)
theorem seqUnlock_wrong3 : ¬ Law { F0 with seqUnlock := fun W m => storeSeq W ((loadSeq W m).1 + 1) (loadSeq W m).2 } := fun q => absurd (q.seqUnlock W0 { m0 with seq := 2 ^ 32 - 1 }) (by decide +kernel)
theorem seqBegin_wrong1 : ¬ Law { F0 with seqBegin := fun W n m => some (loadSeq W m) } := fun q => absurd (same (q.seqBegin (w (fun c _ => good c) fun c m => if c = .yield then { m with seq := 6 } else m) { m0 with seq := 5 }) (law.seqBegin (w (fun c _ => good c) fun c m => if c = .yield then { m with seq := 6 } else m) { m0 with seq := 5 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem seqBegin_wrong2 : ¬ Law { F0 with seqBegin := fun W n m => (Lkc.seqBegin W n m).map fun r => (r.1 - 1, r.2) } := fun q => absurd (same (q.seqBegin (w (fun c _ => good c) fun c m => if c = .yield then { m with seq := 6 } else m) { m0 with seq := 5 }) (law.seqBegin (w (fun c _ => good c) fun c m => if c = .yield then { m with seq := 6 } else m) { m0 with seq := 5 }) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem seqBegin_wrong3 : ¬ Law { F0 with seqBegin := fun W n m => (Lkc.seqBegin W n m).map fun r => (r.1, W.act .yield r.2) } := fun q => absurd (same (q.seqBegin W0 m0) (law.seqBegin W0 m0) (fun _ _ => runs_det) 12 (by decide +kernel)) (by decide +kernel)
theorem seqEnd_wrong1 : ¬ Law { F0 with seqEnd := fun W p m => (1, (Lkc.seqEnd W p m).2) } := fun q => absurd (q.seqEnd W0 2 m0) (by decide +kernel)
theorem seqEnd_wrong2 : ¬ Law { F0 with seqEnd := fun W p m => Lkc.seqEnd (without W fun c => c = .fenceAcquire) p m } := fun q => absurd (q.seqEnd W0 4 m0) (by decide +kernel)
theorem seqEnd_wrong3 : ¬ Law { F0 with seqEnd := fun W p m => Lkc.seqEnd (without W fun c => c = .yield) p m } := fun q => absurd (q.seqEnd W0 2 m0) (by decide +kernel)
theorem seqAfterFork_wrong1 : ¬ Law { F0 with seqAfterFork := fun m => ((Lkc.seqAfterFork m).1, m) } := fun q => absurd (q.seqAfterFork { m0 with seq := 5 }) (by decide +kernel)
theorem seqAfterFork_wrong2 : ¬ Law { F0 with seqAfterFork := fun m => (0, (Lkc.seqAfterFork m).2) } := fun q => absurd (q.seqAfterFork { m0 with seq := 5 }) (by decide +kernel)
theorem seqAfterFork_wrong3 : ¬ Law { F0 with seqAfterFork := fun m => ((Lkc.seqAfterFork m).1, { m with seq := 0 }) } := fun q => absurd (q.seqAfterFork m0) (by decide +kernel)
theorem runlock_wrong1 : ¬ Law { F0 with runlock := fun W m => Lkc.runlock (without W fun c => c = .unparkAll) m } := fun q => absurd (q.runlock W0 { m0 with rw := ⟨false, true, 1⟩ } 0 (by decide +kernel)) (by decide +kernel)
theorem runlock_wrong2 : ¬ Law { F0 with runlock := fun W m => W.act .unparkAll (Lkc.runlock W m) } := fun q => absurd (q.runlock W0 { m0 with rw := ⟨false, true, 2⟩ } 1 (by decide +kernel)) (by decide +kernel)
theorem runlock_wrong3 : ¬ Law { F0 with runlock := fun W m => { Lkc.runlock W m with rw := m.rw } } := fun q => absurd (q.runlock W0 m0 1 (by decide +kernel)) (by decide +kernel)

end PyLean.CoreLibs.Lkc
