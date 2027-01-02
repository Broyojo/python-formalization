import PyLean.CoreLibs.Lkc.Model

/-! The laws for the locks: for each function the operations and calls in order, what is made of each answer, and the words after it. A loop is a relation between its start and its end. -/

namespace PyLean.CoreLibs.Lkc
open PyLean.CoreLibs.Loop
variable {S : Type}

/-- The calls one after the other, whatever they answer -/
def does (W : World S) (l : List Call) (m : M S) : M S := l.foldl (fun m c => (W.ask c m).2) m
/-- After a park of PyMutex: the lock was handed over, the end, or the next turn with the time that is left and the word as it is then -/
def AfterPark (W : World S) (flags : Flags) (endtime t : Int) (s : Ans × M S) : (Bits × Int × M S) ⊕ Int × M S :=
  let on (m : M S) : (Bits × Int × M S) ⊕ Int × M S :=
    let d := W.ask (.deadlineGet endtime) m
    let l := does W [.load] (if 0 < t then d.2 else m)
    .inl (l.bits, if 0 < t then max 0 d.1.r else t, l)
  let c := W.ask .pendingCalls s.2
  if s.1.r = 0 then (if s.1.a = 0 then on s.2 else .inr (1, s.2))
  else if s.1.r = -2 then .inr (0, s.2)
  else if s.1.r = -3 ∧ flags.signals = true then (if c.1.r < 0 then .inr (2, c.2) else on c.2)
  else if s.1.r = -3 ∧ flags.failIntr = true then .inr (2, s.2)
  else on s.2
/-- One turn of the loop of _PyMutex_LockTimed() with the word v that was seen last -/
def LockTurn (W : World S) (flags : Flags) (endtime fair : Int) (p : Bits × Int × M S) : (Bits × Int × M S) ⊕ Int × M S :=
  match p with
  | (⟨false, w⟩, t, m) =>
    let a := does W [if w then .cas 2 3 else .cas 0 1] m
    if a.bits = ⟨false, w⟩ then .inr (1, { a with bits := ⟨true, w⟩ }) else .inl (a.bits, t, a)
  | (⟨true, w⟩, t, m) =>
    let f := W.ask .finalizing m
    let a := if flags.python then f.2 else m
    let p := does W [.cas 1 3] a
    if t = 0 then .inr (0, m)
    else if flags.python = true ∧ f.1.r ≠ 0 then .inr (0, does W [.raise "PythonFinalizationError" "cannot acquire lock at interpreter finalization"] f.2)
    else if w then AfterPark W flags endtime t (W.ask (.park 3 t (some fair) flags.detach) a)
    else if p.bits = ⟨true, false⟩ then AfterPark W flags endtime t (W.ask (.park 3 t (some fair) flags.detach) { p with bits := ⟨true, true⟩ })
    else .inl (p.bits, t, p)
def LockSays (W : World S) (t : Int) (flags : Flags) (m : M S) (r : Int × M S) : Prop :=
  let l := does W [.load] m
  let a := does W [if l.bits.parked then .cas 2 3 else .cas 0 1] l
  let q := if l.bits.locked then l else a
  let n := W.ask .clock q
  if l.bits.locked = false ∧ a.bits = l.bits then r = (1, { a with bits := ⟨true, l.bits.parked⟩ })
  else if t = 0 then r = (0, q)
  else Runs (LockTurn W flags (if 0 < t then min (n.1.r + t) (2 ^ 63 - 1) else 0) ((n.1.r + 1000000 + 2 ^ 63) % 2 ^ 64 - 2 ^ 63)) (q.bits, t, n.2) r
/-- mutex_unpark() with an entry and without one -/
def Unparked (W : World S) (entry : Option Int) (more : Int) (m : M S) : Option Bool × M S :=
  match entry with
  | none => (none, { does W [.store 0] m with bits := ⟨false, false⟩ })
  | some fair =>
    let c := W.ask .clock m
    if fair < c.1.r then (some true, { does W [.store (if more = 0 then 1 else 3)] c.2 with bits := ⟨true, decide (more ≠ 0)⟩ })
    else (some false, { does W [.store (if more = 0 then 0 else 2)] c.2 with bits := ⟨false, decide (more ≠ 0)⟩ })
def UnlockTurn (W : World S) (p : Bits × M S) : (Bits × M S) ⊕ Int × M S :=
  match p with
  | (⟨false, _⟩, m) => .inr (-1, m)
  | (⟨true, true⟩, m) =>
    let u := W.ask .unpark m
    let h := if u.1.r = 0 then Unparked W none 0 u.2 else Unparked W (some u.1.a) u.1.b u.2
    .inr (0, does W [.handed h.1] h.2)
  | (⟨true, false⟩, m) =>
    let a := does W [.cas 1 0] m
    if a.bits = ⟨true, false⟩ then .inr (0, { a with bits := ⟨false, false⟩ }) else .inl (a.bits, a)
def UnlockSays (W : World S) (m : M S) (r : Int × M S) : Prop := Runs (UnlockTurn W) ((does W [.load] m).bits, does W [.load] m) r

def RawLockTurn (W : World S) (me : Nat) (p : Raw × Bool × M S) : (Raw × Bool × M S) ⊕ M S :=
  match p with
  | (v, true, m) => .inl (v, decide ((W.ask (.semaWait (-1)) m).1.r ≠ 0), does W [.semaWait (-1)] m)
  | (⟨false, h⟩, false, m) =>
    let a := does W [.cas (2 * h) (1 + 2 * h)] m
    if a.raw = ⟨false, h⟩ then .inr { a with raw := ⟨true, h⟩ } else .inl (a.raw, false, a)
  | (⟨true, h⟩, false, m) =>
    let a := does W [.cas (1 + 2 * h) (1 + 2 * me)] { m with nexts := m.nexts.set me h }
    if a.raw = ⟨true, h⟩ then .inl (⟨true, h⟩, true, { a with raw := ⟨true, me⟩ }) else .inl (a.raw, false, a)
def RawUnlockTurn (W : World S) (p : Raw × M S) : (Raw × M S) ⊕ Option Unit × M S :=
  match p with
  | (⟨false, _⟩, m) => .inr (none, does W [.fatal "unlocking mutex that is not locked"] m)
  | (⟨true, 0⟩, m) =>
    let a := does W [.cas 1 0] m
    if a.raw = ⟨true, 0⟩ then .inr (some (), { a with raw := ⟨false, 0⟩ }) else .inl (a.raw, a)
  | (⟨true, h + 1⟩, m) =>
    let next := m.nexts.getD (h + 1) 0
    let a := does W [.cas (1 + 2 * (h + 1)) (2 * next)] m
    if a.raw = ⟨true, h + 1⟩ then .inr (some (), does W [.semaWakeup (h + 1)] { a with raw := ⟨false, next⟩ }) else .inl (a.raw, a)

def one (b : Prop) [Decidable b] : Int := if b then 1 else 0
def EventTurn (W : World S) (t : Int) (d : Bool) (m : M S) : M S ⊕ Int × M S :=
  let l := does W [.load] m
  let a := does W [.cas 0 2] l
  let last (m : M S) : M S ⊕ Int × M S := let e := does W [.park 2 t none d, .load] m; .inr (one (e.byte = 1), e)
  if l.byte = 0 then (if a.byte = 0 then last { a with byte := 2 } else .inl a) else if l.byte = 1 then .inr (1, l) else last l
def EventWaitTurn (W : World S) (m : M S) : M S ⊕ M S := match EventTurn W (-1) true m with
  | .inl m => .inl m
  | .inr (r, m) => if r = 0 then .inl m else .inr m
def Once (W : World S) (res : Int) (m : M S) : Option Int × M S :=
  let wake (o m : M S) : M S := if o.byte % 4 < 2 then m else does W [.unparkAll] m
  let f := does W [.exchange 0] m
  let g := does W [.exchange 4] m
  if res = 0 then (some 0, wake g { g with byte := 4 })
  else if res = -1 then (some (-1), wake f { f with byte := 0 })
  else (none, does W [.fatal "invalid result from _PyOnceFlag_CallOnce"] m)
def OnceTurn (W : World S) (arg : Int) (p : Nat × M S) : (Nat × M S) ⊕ Option Int × M S :=
  let (v, m) := p
  let wait (e : Nat) (m : M S) : (Nat × M S) ⊕ Option Int × M S := let w := does W [.park e (-1) none true, .load] m; .inl (w.byte, w)
  if v = 0 then
    let a := does W [.cas 0 1] m
    let f := W.ask (.once arg) { a with byte := 1 }
    if a.byte = 0 then .inr (Once W f.1.r f.2) else .inl (a.byte, a)
  else if v = 4 then .inr (some 0, m)
  else if v % 4 < 2 then
    let a := does W [.cas v (v + 2)] m
    if a.byte = v then wait (v + 2) { a with byte := v + 2 } else .inl (a.byte, a)
  else wait v m

/-- The thread that asks, and the state after the look at the owner -/
def Owner (W : World S) (m : M S) : Nat × M S := let t := W.ask .ident m; ((t.1.r % 2 ^ 64).toNat, does W [.loadThread] t.2)
def own (W : World S) (n : Nat) (m : M S) : M S := { does W [.storeThread n] m with thread := n }
def RecLockSays (W : World S) (t : Int) (flags : Flags) (m : M S) (r : Int × M S) : Prop :=
  let o := Owner W m
  if o.2.thread = o.1 then r = (1, { o.2 with level := (o.2.level + 1) % 2 ^ 64 })
  else ∃ q, LockSays W t flags o.2 q ∧ r = (q.1, if q.1 = 1 then own W o.1 q.2 else q.2)
def RecTryUnlock (W : World S) (m : M S) : Int × M S :=
  let o := Owner W m
  if o.2.thread ≠ o.1 then (-1, o.2)
  else match o.2.level with
    | 0 => (0, does W [.mutexUnlock] (own W 0 o.2))
    | n + 1 => (0, { o.2 with level := n })

def parkedRW (b : RW) : RW := ⟨b.writer, true, b.readers⟩
/-- rwmutex_set_parked_and_wait() with the word b that was seen last -/
def Parked (W : World S) (b : RW) (m : M S) : RW × M S :=
  let wait (m : M S) : RW × M S := let w := does W [.park (parkedRW b).word (-1) none true, .load] m; (w.rw, w)
  let a := does W [.cas b.word (b.word + 2)] m
  if b.parked then wait m else if a.rw = b then wait { a with rw := parkedRW b } else (a.rw, a)
def RLockTurn (W : World S) (p : RW × M S) : (RW × M S) ⊕ M S :=
  match p with
  | (⟨false, false, n⟩, m) =>
    let a := does W [.cas (4 * n) (4 * (n + 1))] m
    if a.rw = ⟨false, false, n⟩ then .inr { a with rw := ⟨false, false, n + 1⟩ } else .inl (a.rw, a)
  | (b, m) => .inl (Parked W b m)
def WLockTurn (W : World S) (p : RW × M S) : (RW × M S) ⊕ M S :=
  match p with
  | (⟨false, w, 0⟩, m) =>
    let a := does W [if w then .cas 2 3 else .cas 0 1] m
    if a.rw = ⟨false, w, 0⟩ then .inr { a with rw := ⟨true, w, 0⟩ } else .inl (a.rw, a)
  | (b, m) => .inl (Parked W b m)

def SeqTurn (W : World S) (p : Nat × M S) : (Nat × M S) ⊕ M S :=
  let (v, m) := p
  let y := does W [.yield, .load] m
  let a := does W [.cas v ((v + 1) % 2 ^ 32)] m
  if v % 2 = 1 then .inl (y.seq, y)
  else if a.seq = v then .inr (does W [.fenceRelease] { a with seq := (v + 1) % 2 ^ 32 })
  else .inl (a.seq, does W [.yield] a)
def ReadTurn (W : World S) (p : Nat × M S) : (Nat × M S) ⊕ Nat × M S :=
  let y := does W [.yield, .load] p.2
  if p.1 % 2 = 0 then .inr p else .inl (y.seq, y)
def seqStore (W : World S) (n : Nat) (m : M S) : M S := { does W [.store n] m with seq := n }

/-- The functions of the law -/
structure Fns (S : Type) where
  yield : World S → M S → M S
  lockTimed : World S → Nat → Int → Flags → M S → Option (Int × M S)
  unpark : World S → Option Int → Int → M S → Option Bool × M S
  tryUnlock : World S → Nat → M S → Option (Int × M S)
  lock : World S → Nat → M S → Option (M S)
  unlock : World S → Nat → M S → Option (Option Unit × M S)
  isLocked : M S → Int
  rawLock : World S → Nat → Nat → M S → Option (M S)
  rawUnlock : World S → Nat → M S → Option (Option Unit × M S)
  isSet : World S → M S → Int × M S
  notify : World S → M S → M S
  waitTimed : World S → Nat → Int → Bool → M S → Option (Int × M S)
  wait : World S → Nat → M S → Option (M S)
  unlockOnce : World S → Int → M S → Option Int × M S
  once : World S → Nat → Int → M S → Option (Option Int × M S)
  ownedBy : World S → Nat → M S → Int × M S
  recIsLocked : World S → M S → Int × M S
  recLock : World S → M S → M S
  recLockTimed : World S → Nat → Int → Flags → M S → Option (Int × M S)
  recTryUnlock : World S → M S → Int × M S
  recUnlock : World S → M S → Option Unit × M S
  recAtFork : World S → Int → M S → M S
  setParked : World S → RW → M S → RW × M S
  readerCount : Nat → Nat
  rlock : World S → Nat → M S → Option (M S)
  runlock : World S → M S → M S
  wlock : World S → Nat → M S → Option (M S)
  wunlock : World S → M S → M S
  seqLock : World S → Nat → M S → Option (M S)
  seqAbandon : World S → M S → M S
  seqUnlock : World S → M S → M S
  seqBegin : World S → Nat → M S → Option (Nat × M S)
  seqEnd : World S → Nat → M S → Int × M S
  seqAfterFork : M S → Int × M S
def fns : Fns S := ⟨Lkc.yield, Lkc.lockTimed, mutexUnpark, Lkc.tryUnlock, Lkc.lock, Lkc.unlock, Lkc.isLocked, Lkc.rawLock, Lkc.rawUnlock, eventIsSet, eventNotify, eventWaitTimed, eventWait, Lkc.unlockOnce, onceSlow, Lkc.ownedBy, Lkc.recIsLocked, Lkc.recLock, Lkc.recLockTimed, Lkc.recTryUnlock, Lkc.recUnlock, Lkc.recAtFork,
  setParkedAndWait, Lkc.readerCount, Lkc.rlock, Lkc.runlock, Lkc.wlock, Lkc.wunlock, Lkc.seqLock, Lkc.seqAbandon, Lkc.seqUnlock, Lkc.seqBegin, Lkc.seqEnd, Lkc.seqAfterFork⟩

structure Law (F : Fns S) : Prop where
  yield : ∀ W m, F.yield W m = does W [.yield] m
  lockTimed : ∀ W t fl m r, (∃ n, F.lockTimed W n t fl m = some r) ↔ LockSays W t fl m r
  unpark : ∀ W e more m, F.unpark W e more m = Unparked W e more m
  tryUnlock : ∀ W m r, (∃ n, F.tryUnlock W n m = some r) ↔ UnlockSays W m r
  lock : ∀ W m r, (∃ n, F.lock W n m = some r) ↔ ∃ q, LockSays W (-1) ⟨true, false, false, false⟩ m q ∧ r = q.2
  unlock : ∀ W m r, (∃ n, F.unlock W n m = some r) ↔ ∃ q, UnlockSays W m q ∧ r = if q.1 < 0 then (none, does W [.fatal "unlocking mutex that is not locked"] q.2) else (some (), q.2)
  isLocked : ∀ m, F.isLocked m = one (m.bits.locked = true)
  rawLock : ∀ W me m r, (∃ n, F.rawLock W n me m = some r) ↔ ∃ q, Runs (RawLockTurn W me) ((does W [.semaInit, .load] m).raw, false, does W [.semaInit, .load] m) q ∧ r = does W [.semaDestroy] q
  rawUnlock : ∀ W m r, (∃ n, F.rawUnlock W n m = some r) ↔ Runs (RawUnlockTurn W) ((does W [.load] m).raw, does W [.load] m) r
  isSet : ∀ W m, F.isSet W m = (one ((does W [.load] m).byte = 1), does W [.load] m)
  notify : ∀ W m, F.notify W m = (let a := does W [.exchange 1] m; if a.byte < 2 then { a with byte := 1 } else does W [.unparkAll] { a with byte := 1 })
  waitTimed : ∀ W t d m r, (∃ n, F.waitTimed W n t d m = some r) ↔ Runs (EventTurn W t d) m r
  wait : ∀ W m r, (∃ n, F.wait W n m = some r) ↔ Runs (EventWaitTurn W) m r
  unlockOnce : ∀ W res m, F.unlockOnce W res m = Once W res m
  once : ∀ W arg m r, (∃ n, F.once W n arg m = some r) ↔ Runs (OnceTurn W arg) ((does W [.load] m).byte, does W [.load] m) r
  ownedBy : ∀ W t m, F.ownedBy W t m = (one ((does W [.loadThread] m).thread = t), does W [.loadThread] m)
  recIsLocked : ∀ W m, F.recIsLocked W m = (one ((Owner W m).2.thread = (Owner W m).1), (Owner W m).2)
  recLock : ∀ W m, F.recLock W m = (let o := Owner W m; if o.2.thread = o.1 then { o.2 with level := (o.2.level + 1) % 2 ^ 64 } else own W o.1 (does W [.mutexLock] o.2))
  recLockTimed : ∀ W t fl m r, (∃ n, F.recLockTimed W n t fl m = some r) ↔ RecLockSays W t fl m r
  recTryUnlock : ∀ W m, F.recTryUnlock W m = RecTryUnlock W m
  recUnlock : ∀ W m, F.recUnlock W m = (let r := RecTryUnlock W m; if r.1 = 0 then (some (), r.2) else (none, does W [.fatal "unlocking a recursive mutex that is not owned by the current thread"] r.2))
  recAtFork : ∀ W owned m, F.recAtFork W owned m = (if owned = 0 then { m with bits := ⟨false, false⟩, thread := 0, level := 0 } else (let t := W.ask .ident { m with bits := ⟨true, false⟩ }; own W (t.1.r % 2 ^ 64).toNat t.2))
  setParked : ∀ W b m, F.setParked W b m = Parked W b m
  readerCount : ∀ b : RW, F.readerCount b.word = b.readers
  rlock : ∀ W m r, (∃ n, F.rlock W n m = some r) ↔ Runs (RLockTurn W) ((does W [.load] m).rw, does W [.load] m) r
  runlock : ∀ W m n, (does W [.subReader] m).rw.readers = n + 1 → F.runlock W m = (let a := does W [.subReader] m; let b := { a with rw := ⟨a.rw.writer, a.rw.parked, n⟩ }; if n = 0 ∧ a.rw.parked = true then does W [.unparkAll] b else b)
  wlock : ∀ W m r, (∃ n, F.wlock W n m = some r) ↔ Runs (WLockTurn W) ((does W [.load] m).rw, does W [.load] m) r
  wunlock : ∀ W m, F.wunlock W m = (let a := does W [.exchange 0] m; let b := { a with rw := ⟨false, false, 0⟩ }; if a.rw.parked then does W [.unparkAll] b else b)
  seqLock : ∀ W m r, (∃ n, F.seqLock W n m = some r) ↔ Runs (SeqTurn W) ((does W [.load] m).seq, does W [.load] m) r
  seqAbandon : ∀ W m, F.seqAbandon W m = (let a := does W [.load] m; seqStore W (if a.seq % 2 ^ 32 = 0 then 2 ^ 32 - 1 else a.seq % 2 ^ 32 - 1) a)
  seqUnlock : ∀ W m, F.seqUnlock W m = (let a := does W [.load] m; seqStore W ((a.seq + 1) % 2 ^ 32) a)
  seqBegin : ∀ W m r, (∃ n, F.seqBegin W n m = some r) ↔ Runs (ReadTurn W) ((does W [.load] m).seq, does W [.load] m) r
  seqEnd : ∀ W p m, F.seqEnd W p m = (let a := does W [.fenceAcquire, .load] m; if a.seq = p then (1, a) else (0, does W [.yield] a))
  seqAfterFork : ∀ m, F.seqAfterFork m = if m.seq % 2 = 0 then (0, m) else (1, { m with seq := 0 })

end PyLean.CoreLibs.Lkc
