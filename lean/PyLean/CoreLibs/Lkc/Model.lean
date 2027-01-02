import PyLean.CoreLibs.Sgh.Loop

/-!
The locks of Python/lock.c: PyMutex, _PyRawMutex, PyEvent, _PyOnceFlag, _PyRecursiveMutex, _PyRWMutex and _PySeqLock.

The words of the locks are fields of a state. Each atomic operation, and each call out of the file, is first told to the world, which can change all of the state, as other threads do; then the operation is done on what is there. The parking lot, the semaphores, the clock and the calls into the interpreter are answered by the world.
-/

namespace PyLean.CoreLibs.Lkc
open PyLean.CoreLibs.Loop

/-- PyMutex._bits: _Py_LOCKED, 1, and _Py_HAS_PARKED, 2 -/
structure Bits where
  locked : Bool
  parked : Bool
  deriving DecidableEq, Repr
def Bits.word (b : Bits) : Nat := (if b.locked then 1 else 0) + if b.parked then 2 else 0
/-- _PyRWMutex.bits: _Py_WRITE_LOCKED, 1, _Py_HAS_PARKED, 2, and the number of readers above -/
structure RW where
  writer : Bool
  parked : Bool
  readers : Nat
  deriving DecidableEq, Repr
def RW.word (b : RW) : Nat := (if b.writer then 1 else 0) + (if b.parked then 2 else 0) + 4 * b.readers
/-- _PyRawMutex.v: _Py_LOCKED and the pointer to the first waiter; a waiter is a number, 0 is NULL -/
structure Raw where
  locked : Bool
  head : Nat
  deriving DecidableEq, Repr
def Raw.word (b : Raw) : Nat := (if b.locked then 1 else 0) + 2 * b.head

/-- nexts: the field next of the waiters 1, 2 and so on, with a place for each waiter that there is; byte: the byte of a PyEvent or a _PyOnceFlag -/
structure M (S : Type) where
  bits : Bits
  byte : Nat
  rw : RW
  raw : Raw
  nexts : List Nat
  thread : Nat
  level : Nat
  seq : Nat
  rest : S
  deriving DecidableEq

/-- _PyLockFlags: _PY_LOCK_DETACH, _PY_LOCK_HANDLE_SIGNALS, _PY_FAIL_IF_INTERRUPTED, _PY_LOCK_PYTHONLOCK -/
structure Flags where
  detach : Bool
  signals : Bool
  failIntr : Bool
  python : Bool
  deriving DecidableEq, Repr

/-- The atomic operations, with the words in them, and the calls. park has the expected word, the time, time_to_be_fair when there is an entry, and detach; its answer has handed_off in a. unpark answers in r if there is a waiter, in a its time_to_be_fair and in b has_more_waiters; handed tells what mutex_unpark() left in its entry. semaWait has the time. once is the call of fn with its argument, a pointer as a number. -/
inductive Call
  | load | cas (expected new : Nat) | store (n : Nat) | exchange (n : Nat) | subReader | loadThread | storeThread (n : Nat) | fenceRelease | fenceAcquire
  | yield | clock | deadlineGet (t : Int) | finalizing | raise (cls text : String) | fatal (text : String) | pendingCalls
  | park (expected : Nat) (timeout : Int) (fair : Option Int) (detach : Bool) | unpark | handed (b : Option Bool) | unparkAll
  | semaInit | semaWait (time : Int) | semaWakeup (w : Nat) | semaDestroy
  | ident | mutexLock | mutexUnlock | once (arg : Int)
  deriving DecidableEq, Repr
structure Ans where
  r : Int := 0
  a : Int := 0
  b : Int := 0
  deriving DecidableEq
structure World (S : Type) where
  ask : Call → M S → Ans × M S

variable {S : Type} (W : World S)
def World.act (c : Call) (m : M S) : M S := (W.ask c m).2

def FAILURE : Int := 0
def ACQUIRED : Int := 1
def INTR : Int := 2
def PARK_OK : Int := 0
def PARK_TIMEOUT : Int := -2
def PARK_INTR : Int := -3

def loadBits (m : M S) : Bits × M S := let m := W.act .load m; (m.bits, m)
/-- The compare and exchange: if it was done, and what was there else -/
def casBits (e n : Bits) (m : M S) : Bool × Bits × M S :=
  let m := W.act (.cas e.word n.word) m
  if m.bits = e then (true, e, { m with bits := n }) else (false, m.bits, m)
def loadByte (m : M S) : Nat × M S := let m := W.act .load m; (m.byte, m)
def casByte (e n : Nat) (m : M S) : Bool × Nat × M S :=
  let m := W.act (.cas e n) m
  if m.byte = e then (true, e, { m with byte := n }) else (false, m.byte, m)
def exchangeByte (n : Nat) (m : M S) : Nat × M S := let m := W.act (.exchange n) m; (m.byte, { m with byte := n })
def loadRW (m : M S) : RW × M S := let m := W.act .load m; (m.rw, m)
def casRW (e n : RW) (m : M S) : Bool × RW × M S :=
  let m := W.act (.cas e.word n.word) m
  if m.rw = e then (true, e, { m with rw := n }) else (false, m.rw, m)
def loadRaw (m : M S) : Raw × M S := let m := W.act .load m; (m.raw, m)
def casRaw (e n : Raw) (m : M S) : Bool × Raw × M S :=
  let m := W.act (.cas e.word n.word) m
  if m.raw = e then (true, e, { m with raw := n }) else (false, m.raw, m)
def loadSeq (m : M S) : Nat × M S := let m := W.act .load m; (m.seq, m)
def casSeq (e n : Nat) (m : M S) : Bool × Nat × M S :=
  let m := W.act (.cas e n) m
  if m.seq = e then (true, e, { m with seq := n }) else (false, m.seq, m)

/-- lock.c:44-51 -/
def yield (m : M S) : M S := W.act .yield m

/-- _PyTime_Add(), pytime.c:115-138 -/
def addTime (a b : Int) : Int :=
  if b > 0 ∧ a > 2 ^ 63 - 1 - b then 2 ^ 63 - 1 else if b < 0 ∧ a < -2 ^ 63 - b then -2 ^ 63 else a + b
/-- A PyTime_t, with 64 bits; the sum with TIME_TO_BE_FAIR_NS is not checked -/
def wrap (n : Int) : Int := (n + 2 ^ 63) % 2 ^ 64 - 2 ^ 63
/-- lock.c:148-156 -/
def lockNext (endtime timeout : Int) (m : M S) : (Bits × Int × M S) ⊕ Int × M S :=
  let (timeout, m) := if timeout > 0 then (let (a, m) := W.ask (.deadlineGet endtime) m; (if a.r ≤ 0 then 0 else a.r, m)) else (timeout, m)
  let (v, m) := loadBits W m
  .inl (v, timeout, m)
/-- lock.c:124-156: after the park -/
def lockParked (flags : Flags) (endtime timeout : Int) (ret : Ans) (m : M S) : (Bits × Int × M S) ⊕ Int × M S :=
  if ret.r = PARK_OK then
    if ret.a ≠ 0 then .inr (ACQUIRED, m) else lockNext W endtime timeout m
  else if ret.r = PARK_INTR ∧ flags.signals then
    let (r, m) := W.ask .pendingCalls m
    if r.r < 0 then .inr (INTR, m) else lockNext W endtime timeout m
  else if ret.r = PARK_INTR ∧ flags.failIntr then .inr (INTR, m)
  else if ret.r = PARK_TIMEOUT then .inr (FAILURE, m)
  else lockNext W endtime timeout m
/-- lock.c:86-157: one turn of the loop with v and timeout -/
def lockTurn (flags : Flags) (endtime fair : Int) (p : Bits × Int × M S) : (Bits × Int × M S) ⊕ Int × M S :=
  let (v, timeout, m) := p
  if !v.locked then
    let (got, v, m) := casBits W v { v with locked := true } m
    if got then .inr (ACQUIRED, m) else .inl (v, timeout, m)
  else if timeout = 0 then .inr (FAILURE, m)
  else
    let (fin, m) := if flags.python then (let (a, m) := W.ask .finalizing m; (decide (a.r ≠ 0), m)) else (false, m)
    if fin then .inr (FAILURE, W.act (.raise "PythonFinalizationError" "cannot acquire lock at interpreter finalization") m)
    else
      let (ok, v, newv, m) :=
        if !v.parked then
          let newv := { v with parked := true }
          let (got, v, m) := casBits W v newv m
          (got, v, newv, m)
        else (true, v, v, m)
      if !ok then .inl (v, timeout, m)
      else
        let (ret, m) := W.ask (.park newv.word timeout (some fair) flags.detach) m
        lockParked W flags endtime timeout ret m
/-- lock.c:58-157, after the first load -/
def lockSeen (fuel : Nat) (timeout : Int) (flags : Flags) (v : Bits) (m : M S) : Option (Int × M S) :=
  let (got, v, m) := if !v.locked then casBits W v { v with locked := true } m else (false, v, m)
  if got then some (ACQUIRED, m)
  else if timeout = 0 then some (FAILURE, m)
  else
    let (now, m) := W.ask .clock m
    let endtime := if timeout > 0 then addTime now.r timeout else 0
    turns (lockTurn W flags endtime (wrap (now.r + 1000000))) fuel (v, timeout, m)
/-- lock.c:54-158 -/
def lockTimed (fuel : Nat) (timeout : Int) (flags : Flags) (m : M S) : Option (Int × M S) :=
  let (v, m) := loadBits W m
  lockSeen W fuel timeout flags v m
/-- lock.c:161-181: handed_off of the entry, when there is one -/
def mutexUnpark (entry : Option Int) (more : Int) (m : M S) : Option Bool × M S :=
  let (v, handed, m) : Bits × Option Bool × M S := match entry with
    | some fair =>
      let (now, m) := W.ask .clock m
      let should := decide (now.r > fair)
      (⟨should, decide (more ≠ 0)⟩, some should, m)
    | none => (⟨false, false⟩, none, m)
  (handed, { W.act (.store v.word) m with bits := v })
/-- _PyParkingLot_Unpark() with mutex_unpark() -/
def unparkOne (m : M S) : M S :=
  let (a, m) := W.ask .unpark m
  let (h, m) := mutexUnpark W (if a.r ≠ 0 then some a.a else none) (if a.r ≠ 0 then a.b else 0) m
  W.act (.handed h) m
/-- lock.c:187-201 -/
def unlockTurn (p : Bits × M S) : (Bits × M S) ⊕ Int × M S :=
  let (v, m) := p
  if !v.locked then .inr (-1, m)
  else if v.parked then .inr (0, unparkOne W m)
  else
    let (got, v, m) := casBits W v ⟨false, false⟩ m
    if got then .inr (0, m) else .inl (v, m)
/-- lock.c:184-202 -/
def tryUnlock (fuel : Nat) (m : M S) : Option (Int × M S) := turns (unlockTurn W) fuel (loadBits W m)
/-- lock.c:658-661 -/
def lock (fuel : Nat) (m : M S) : Option (M S) := (lockTimed W fuel (-1) ⟨true, false, false, false⟩ m).map (·.2)
/-- Py_FatalError(): the process ends, which is none -/
def die (text : String) (m : M S) : Option Unit × M S := (none, W.act (.fatal text) m)
/-- lock.c:665-670 -/
def unlock (fuel : Nat) (m : M S) : Option (Option Unit × M S) :=
  (tryUnlock W fuel m).map fun (r, m) => if r < 0 then die W "unlocking mutex that is not locked" m else (some (), m)
/-- lock.c:675-678, with _PyMutex_IsLocked() of pylock.h:73-77 -/
def isLocked (m : M S) : Int := if m.bits.locked then 1 else 0

/-- lock.c:218-246: one turn with v, or one more wait for the semaphore, when this waiter, me, is in the list. waiter.next is stored before the exchange, where other threads cannot see the waiter yet. -/
def rawLockTurn (me : Nat) (p : Raw × Bool × M S) : (Raw × Bool × M S) ⊕ M S :=
  let (v, wait, m) := p
  if wait then
    let (res, m) := W.ask (.semaWait (-1)) m
    if res.r ≠ PARK_OK then .inl (v, true, m) else .inl (v, false, m)
  else if !v.locked then
    let (got, v, m) := casRaw W v { v with locked := true } m
    if got then .inr m else .inl (v, false, m)
  else
    let m := { m with nexts := m.nexts.set me v.head }
    let (got, v, m) := casRaw W v ⟨true, me⟩ m
    if got then .inl (v, true, m) else .inl (v, false, m)
/-- lock.c:212-249 -/
def rawLock (fuel : Nat) (me : Nat) (m : M S) : Option (M S) :=
  let (v, m) := loadRaw W (W.act .semaInit m)
  (turns (rawLockTurn W me) fuel (v, false, m)).map (W.act .semaDestroy)
/-- lock.c:255-273 -/
def rawUnlockTurn (p : Raw × M S) : (Raw × M S) ⊕ Option Unit × M S :=
  let (v, m) := p
  if !v.locked then .inr (die W "unlocking mutex that is not locked" m)
  else if v.head ≠ 0 then
    let waiter := v.head
    let next := m.nexts.getD waiter 0
    let (got, v, m) := casRaw W v ⟨false, next⟩ m
    if got then .inr (some (), W.act (.semaWakeup waiter) m) else .inl (v, m)
  else
    let (got, v, m) := casRaw W v ⟨false, 0⟩ m
    if got then .inr (some (), m) else .inl (v, m)
/-- lock.c:252-274 -/
def rawUnlock (fuel : Nat) (m : M S) : Option (Option Unit × M S) := turns (rawUnlockTurn W) fuel (loadRaw W m)

/-- lock.c:277-281 -/
def eventIsSet (m : M S) : Int × M S := let (v, m) := loadByte W m; (if v = 1 then 1 else 0, m)
/-- lock.c:284-299 -/
def eventNotify (m : M S) : M S :=
  let (v, m) := exchangeByte W 1 m
  if v = 0 then m else if v = 1 then m else W.act .unparkAll m
/-- lock.c:314-328, with the byte v that was seen -/
def eventSeen (timeout : Int) (detach : Bool) (v : Nat) (m : M S) : M S ⊕ Int × M S :=
  if v = 1 then .inr (1, m)
  else
    let (ok, m) := if v = 0 then (let (got, _, m) := casByte W v 2 m; (got, m)) else (true, m)
    if !ok then .inl m
    else
      let m := W.act (.park 2 timeout none detach) m
      let (v, m) := loadByte W m
      .inr (if v = 1 then 1 else 0, m)
/-- lock.c:312-328 -/
def eventTurn (timeout : Int) (detach : Bool) (m : M S) : M S ⊕ Int × M S := let (v, m) := loadByte W m; eventSeen W timeout detach v m
/-- lock.c:309-329 -/
def eventWaitTimed (fuel : Nat) (timeout : Int) (detach : Bool) (m : M S) : Option (Int × M S) := turns (eventTurn W timeout detach) fuel m
/-- lock.c:302-306: the calls of PyEvent_WaitTimed() one after the other -/
def eventWait (fuel : Nat) (m : M S) : Option (M S) :=
  turns (fun m => match eventTurn W (-1) true m with
    | .inl m => .inl m
    | .inr (r, m) => if r = 0 then .inl m else .inr m) fuel m

/-- lock.c:332-353 -/
def unlockOnce (res : Int) (m : M S) : Option Int × M S :=
  let new : Option Nat := if res = -1 then some 0 else if res = 0 then some 4 else none
  match new with
  | none => (none, W.act (.fatal "invalid result from _PyOnceFlag_CallOnce") m)
  | some new =>
    let (old, m) := exchangeByte W new m
    (some res, if old / 2 % 2 ≠ 0 then W.act .unparkAll m else m)
/-- lock.c:359-386 -/
def onceTurn (arg : Int) (p : Nat × M S) : (Nat × M S) ⊕ Option Int × M S :=
  let (v, m) := p
  if v = 0 then
    let (got, v, m) := casByte W v 1 m
    if !got then .inl (v, m)
    else
      let (res, m) := W.ask (.once arg) m
      .inr (unlockOnce W res.r m)
  else if v = 4 then .inr (some 0, m)
  else
    let (ok, v, m) :=
      if v / 2 % 2 = 0 then
        let new := v + 2
        let (got, v, m) := casByte W v new m
        if got then (true, new, m) else (false, v, m)
      else (true, v, m)
    if !ok then .inl (v, m) else .inl (loadByte W (W.act (.park v (-1) none true) m))
/-- lock.c:356-387 -/
def onceSlow (fuel : Nat) (arg : Int) (m : M S) : Option (Option Int × M S) := turns (onceTurn W arg) fuel (loadByte W m)

/-- lock.c:390-393 -/
def ownedBy (tid : Nat) (m : M S) : Int × M S := let m := W.act .loadThread m; (if m.thread = tid then 1 else 0, m)
/-- lock.c:396-399 -/
def recIsLocked (m : M S) : Int × M S := let (t, m) := W.ask .ident m; ownedBy W (t.r % 2 ^ 64).toNat m
def storeThread (n : Nat) (m : M S) : M S := { W.act (.storeThread n) m with thread := n }
/-- lock.c:402-412 -/
def recLock (m : M S) : M S :=
  let (t, m) := W.ask .ident m
  let (own, m) := ownedBy W (t.r % 2 ^ 64).toNat m
  if own ≠ 0 then { m with level := (m.level + 1) % 2 ^ 64 }
  else storeThread W (t.r % 2 ^ 64).toNat (W.act .mutexLock m)
/-- lock.c:415-428 -/
def recLockTimed (fuel : Nat) (timeout : Int) (flags : Flags) (m : M S) : Option (Int × M S) :=
  let (t, m) := W.ask .ident m
  let (own, m) := ownedBy W (t.r % 2 ^ 64).toNat m
  if own ≠ 0 then some (ACQUIRED, { m with level := (m.level + 1) % 2 ^ 64 })
  else (lockTimed W fuel timeout flags m).map fun (s, m) => (s, if s = ACQUIRED then storeThread W (t.r % 2 ^ 64).toNat m else m)
/-- lock.c:440-454 -/
def recTryUnlock (m : M S) : Int × M S :=
  let (t, m) := W.ask .ident m
  let (own, m) := ownedBy W (t.r % 2 ^ 64).toNat m
  if own = 0 then (-1, m)
  else if m.level > 0 then (0, { m with level := m.level - 1 })
  else (0, W.act .mutexUnlock (storeThread W 0 m))
/-- lock.c:431-437 -/
def recUnlock (m : M S) : Option Unit × M S :=
  let (r, m) := recTryUnlock W m
  if r < 0 then die W "unlocking a recursive mutex that is not owned by the current thread" m else (some (), m)
/-- lock.c:463-472 -/
def recAtFork (owned : Int) (m : M S) : M S :=
  if owned ≠ 0 then
    let m := { m with bits := ⟨true, false⟩ }
    let (t, m) := W.ask .ident m
    storeThread W (t.r % 2 ^ 64).toNat m
  else { m with bits := ⟨false, false⟩, thread := 0, level := 0 }

/-- lock.c:480-494 -/
def setParkedAndWait (bits : RW) (m : M S) : RW × M S :=
  let (ok, bits, m) :=
    if !bits.parked then
      let new := { bits with parked := true }
      let (got, b, m) := casRW W bits new m
      if got then (true, new, m) else (false, b, m)
    else (true, bits, m)
  if !ok then (bits, m) else loadRW W (W.act (.park bits.word (-1) none true) m)
/-- lock.c:498-501 -/
def readerCount (bits : Nat) : Nat := bits >>> 2
/-- lock.c:508-531 -/
def rlockTurn (p : RW × M S) : (RW × M S) ⊕ M S :=
  let (bits, m) := p
  if bits.writer then .inl (setParkedAndWait W bits m)
  else if bits.parked then .inl (setParkedAndWait W bits m)
  else
    let (got, bits, m) := casRW W bits { bits with readers := bits.readers + 1 } m
    if got then .inr m else .inl (bits, m)
/-- lock.c:504-532 -/
def rlock (fuel : Nat) (m : M S) : Option (M S) := turns (rlockTurn W) fuel (loadRW W m)
/-- lock.c:535-545 -/
def runlock (m : M S) : M S :=
  let m := W.act .subReader m
  let bits : RW := { m.rw with readers := m.rw.readers - 1 }
  let m := { m with rw := bits }
  if readerCount bits.word = 0 ∧ bits.parked then W.act .unparkAll m else m
/-- lock.c:552-565 -/
def wlockTurn (p : RW × M S) : (RW × M S) ⊕ M S :=
  let (bits, m) := p
  if !bits.writer && bits.readers == 0 then
    let (got, bits, m) := casRW W bits { bits with writer := true } m
    if got then .inr m else .inl (bits, m)
  else .inl (setParkedAndWait W bits m)
/-- lock.c:548-566 -/
def wlock (fuel : Nat) (m : M S) : Option (M S) := turns (wlockTurn W) fuel (loadRW W m)
/-- lock.c:569-579 -/
def wunlock (m : M S) : M S :=
  let m := W.act (.exchange 0) m
  let old : RW := m.rw
  let m := { m with rw := ⟨false, false, 0⟩ }
  if old.parked then W.act .unparkAll m else m

/-- lock.c:587-601 -/
def seqTurn (p : Nat × M S) : (Nat × M S) ⊕ M S :=
  let (prev, m) := p
  if prev % 2 = 1 then .inl (loadSeq W (yield W m))
  else
    let (got, prev, m) := casSeq W prev ((prev + 1) % 2 ^ 32) m
    if got then .inr (W.act .fenceRelease m) else .inl (prev, yield W m)
/-- lock.c:583-602 -/
def seqLock (fuel : Nat) (m : M S) : Option (M S) := turns (seqTurn W) fuel (loadSeq W m)
def storeSeq (n : Nat) (m : M S) : M S := { W.act (.store n) m with seq := n }
/-- lock.c:604-609 -/
def seqAbandon (m : M S) : M S := let (s, m) := loadSeq W m; storeSeq W ((s + (2 ^ 32 - 1)) % 2 ^ 32) m
/-- lock.c:611-616 -/
def seqUnlock (m : M S) : M S := let (s, m) := loadSeq W m; storeSeq W ((s + 1) % 2 ^ 32) m
/-- lock.c:618-627 -/
def seqBegin (fuel : Nat) (m : M S) : Option (Nat × M S) :=
  turns (fun (p : Nat × M S) => if p.1 % 2 = 1 then .inl (loadSeq W (yield W p.2)) else .inr p) fuel (loadSeq W m)
/-- lock.c:629-642 -/
def seqEnd (previous : Nat) (m : M S) : Int × M S :=
  let (s, m) := loadSeq W (W.act .fenceAcquire m)
  if s = previous then (1, m) else (0, yield W m)
/-- lock.c:644-654 -/
def seqAfterFork (m : M S) : Int × M S := if m.seq % 2 = 1 then (1, { m with seq := 0 }) else (0, m)

end PyLean.CoreLibs.Lkc
