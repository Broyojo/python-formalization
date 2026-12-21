import PyLean.PyIO.BufCAttrs
import PyLean.PyIO.BufProps

/-!
Whole-body statements for the write-flush path of `Modules/_io/bufferedio.c` (3.15.2) over the
C model `BC2`: the loop and body of `_bufferedwriter_flush_unlocked`,
`buffered_flush_and_rewind_unlocked`, `_io__Buffered_flush_impl`, and the write path after a
failed flush (`_buffered_check_blocking_error`, `_set_BlockingIOError`).

The raw stream is the harness raw of `PyIO/BufRaw.lean`, whose `write` answers any count, `None`,
a str, an out-of-range int or an exception of any class; the statements hold for every hook
(re-entering callbacks) and handler unless a hypothesis says otherwise.
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

/-! ## `_bufferedwriter_flush_unlocked` -/

/-- One iteration of the loop of `_bufferedwriter_flush_unlocked` (bufferedio.c:2039-2059), for
every fuel, state, hook and handler: with `write_pos < write_end`, one
`_bufferedwriter_raw_write(self, self->buffer + write_pos, write_end - write_pos)` (`rawWrite`,
whose answers `RawWriteChecks` pins: a count in `[0, len]` or `-2`); its failure (`-1`)
propagates with the state as the call left it (:2044-2045); `-2`, a raw `write` that answered
`None`, raises `BlockingIOError(errno, 'write could not complete without blocking', 0)`
(`_set_BlockingIOError`, :2047-2050), keeping what earlier iterations wrote (`write_pos`
advanced); a count `n` advances `write_pos` by `n` from its value after the call and sets
`raw_pos = write_pos` (:2052-2053); then `PyErr_CheckSignals()` (:2057-2058): a pending
signal's handler that raises (the oracle `BufS.signal`) ends the loop with that exception, the
partial state kept; otherwise the loop goes on. With `write_pos >= write_end` it ends.

Wrong functions that fail: one that reports `characters_written` as the bytes written so far
(the `None` answer after a partial write gives 0), one that resets the buffer on `-2` (the
partial state is kept), one that adds `n` to the `write_pos` read before the call (a re-entered
write moves it), one that stops after one partial write, one that ignores a signal handler's
exception (or checks signals before advancing `write_pos`). -/
def FlushLoopCSpec : Prop := ∀ (fuel : Nat) (R : CH) (s : BufS),
  BC2.flushLoop (fuel + 1) R s =
    if s.writePos < s.writeEnd then
      match BC2.rawWrite (BC2.bufPtr s s.writePos) (some s.bufGen)
          (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat) (BC2.fuelOf s) R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok n) =>
        if n = -2 then (s1, .error (BC2.blocking 0))
        else
          let s2 := { s1 with writePos := s1.writePos + n, rawPos := s1.writePos + n }
          match s2.signal with
          | some e => ({ s2 with signal := none }, .error e)
          | none => BC2.flushLoop fuel R s2
    else (s, .ok ())

theorem flushLoopCSpec_proven : FlushLoopCSpec := by
  intro fuel R s
  simp only [BC2.flushLoop, BC2.bind_def, BC2.get_apply]
  by_cases hw : s.writePos < s.writeEnd
  · simp only [hw, decide_true, ite_true, BC2.bind_def]
    rcases BC2.rawWrite (BC2.bufPtr s s.writePos) (some s.bufGen)
        (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat) (BC2.fuelOf s) R s with
      ⟨s1, e | n⟩
    · rfl
    · by_cases h2 : n = -2
      · simp only [h2, ite_true]; rfl
      · simp only [h2, ite_false, BC2.pure_apply, BC2.mod, BC2.bind_def, BC2.checkSignals,
          BC2.get_apply]
        rcases hs : s1.signal with _ | e <;>
          simp [hs, BC2.thr, BC2.mod, BC2.bind_def, BC2.pure_apply, BC2.get_apply]
  · simp [hw, BC2.pure_apply]

/-- `_bufferedwriter_flush_unlocked` (bufferedio.c:2023-2077), for every state, hook and handler:

1. no valid write buffer, or `write_pos == write_end`: `goto end` (:2028-2029), which resets
   the write buffer (`write_pos = 0`, `write_end = -1`, :2072) with no call;
2. otherwise `rewind = RAW_OFFSET + (pos - write_pos)` (:2031); a non-zero rewind seeks the raw
   by `-rewind` from the current position (`_buffered_raw_seek(self, -rewind, 1)`, :2033),
   whose failure propagates (:2034-2036) and whose success lowers `raw_pos` by `rewind`
   (:2037); then the loop (`FlushLoopCSpec`), whose failure propagates with the write buffer as
   it is, and on success the reset of 1.

So (3), whenever it returns successfully, for every hook, the write buffer is invalid and
`write_pos = 0`: the guarantee of the comment :2063-2071 (bpo-32228) that `tell()` relies on.
A failure (`goto error`, :2075-2076: the seek's, a raw write's, the `BlockingIOError` of `None`,
a signal handler's) returns at once with `write_pos` as far as the loop got and the buffer not
reset: the error arms of 1-2 and of `FlushLoopCSpec`, which return the failing step's state as
it is (no `write_pos = 0`, no `write_end = -1`).

Wrong functions that fail: one that rewinds by `rewind` instead of `-rewind`, or skips the
seek's failure (2); one that resets the buffer on failure (2, the partial state is the
documented `BlockingIOError` contract); one that returns without the reset (3); one that seeks
when `rewind == 0` (2, the log). -/
def FlushUnlockedCSpec : Prop :=
  (∀ (R : CH) (s : BufS),
    BC2.flushUnlocked R s =
      if !BC2.validWrite s || s.writePos == s.writeEnd then
        ({ s with writePos := 0, writeEnd := -1 }, .ok ())
      else
        let rewind := BC2.rawOffset s + (s.pos - s.writePos)
        let pre : BufS × Py Unit :=
          if rewind ≠ 0 then
            match BC2.rawSeek (-rewind) 1 R s with
            | (s1, .error e) => (s1, .error e)
            | (s1, .ok _) => ({ s1 with rawPos := s1.rawPos - rewind }, .ok ())
          else (s, .ok ())
        match pre with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok ()) =>
          match BC2.flushLoop (BC2.fuelOf s1 + (s1.writeEnd - s1.writePos).toNat) R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => ({ s2 with writePos := 0, writeEnd := -1 }, .ok ())) ∧
  (∀ (R : CH) (s s' : BufS), BC2.flushUnlocked R s = (s', .ok ()) →
    BC2.validWrite s' = false ∧ s'.writePos = 0)

theorem flushUnlocked_eq (R : CH) (s : BufS) :
    BC2.flushUnlocked R s =
      if !BC2.validWrite s || s.writePos == s.writeEnd then
        ({ s with writePos := 0, writeEnd := -1 }, .ok ())
      else
        let rewind := BC2.rawOffset s + (s.pos - s.writePos)
        let pre : BufS × Py Unit :=
          if rewind ≠ 0 then
            match BC2.rawSeek (-rewind) 1 R s with
            | (s1, .error e) => (s1, .error e)
            | (s1, .ok _) => ({ s1 with rawPos := s1.rawPos - rewind }, .ok ())
          else (s, .ok ())
        match pre with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok ()) =>
          match BC2.flushLoop (BC2.fuelOf s1 + (s1.writeEnd - s1.writePos).toNat) R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => ({ s2 with writePos := 0, writeEnd := -1 }, .ok ()) := by
  simp only [BC2.flushUnlocked, BC2.bind_def, BC2.get_apply]
  by_cases hv : (!BC2.validWrite s || s.writePos == s.writeEnd) = true
  · simp only [hv, ite_true]; rfl
  · simp only [hv, Bool.false_eq_true, ite_false]
    by_cases hr : BC2.rawOffset s + (s.pos - s.writePos) = 0
    · simp only [ne_eq, hr, not_true_eq_false, ite_false, BC2.pure_apply, BC2.bind_def, BC2.get_apply]
      rcases BC2.flushLoop _ R _ with ⟨s2, e | u⟩ <;> rfl
    · simp only [ne_eq, hr, not_false_eq_true, ite_true, BC2.bind_def]
      rcases BC2.rawSeek (-(BC2.rawOffset s + (s.pos - s.writePos))) 1 R s with ⟨s1, e | v⟩
      · rfl
      · simp only [BC2.mod, BC2.get_apply, BC2.bind_def]
        rcases BC2.flushLoop _ R _ with ⟨s2, e | u⟩ <;> rfl

theorem flushUnlocked_resets (R : CH) (s s' : BufS) (h : BC2.flushUnlocked R s = (s', .ok ())) :
    BC2.validWrite s' = false ∧ s'.writePos = 0 := by
  rw [flushUnlocked_eq] at h
  have fin : ∀ s2 : BufS, s' = { s2 with writePos := 0, writeEnd := -1 } →
      BC2.validWrite s' = false ∧ s'.writePos = 0 := by
    intro s2 h2; subst h2; simp [BC2.validWrite]
  split at h
  · simp only [Prod.mk.injEq] at h; exact fin _ h.1.symm
  · dsimp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Prod.mk.injEq] at h; exact fin _ h.1.symm

theorem flushUnlockedCSpec_proven : FlushUnlockedCSpec := ⟨flushUnlocked_eq, flushUnlocked_resets⟩

/-! ## `buffered_flush_and_rewind_unlocked`, `flush()` -/

/-- `buffered_flush_and_rewind_unlocked` (bufferedio.c:907-927), for every state, hook and
handler:

1. `_bufferedwriter_flush_unlocked`'s failure propagates as it left the state (:912-914);
2. after it, a non-readable object (a writer) is done: `None`;
3. a readable one (a random) seeks the raw to the logical position,
   `_buffered_raw_seek(self, -RAW_OFFSET, 1)` (:921), then drops the read buffer (:922) whether
   the seek failed or not, and only then propagates the seek's failure (:923-924) (a seek
   whose callback killed the process, `attempt`'s error, ends there).

Wrong functions that fail: one that drops the read buffer only on success (3, a failing
seek must still leave `read_end = -1`); one that seeks before flushing (the log); one that
seeks a writer (2); one that seeks by `+RAW_OFFSET` (3). -/
def FlushRewindCSpec : Prop :=
  (∀ (R : CH) (s : BufS),
    BC2.flushRewind R s =
      match BC2.flushUnlocked R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        if s1.readable then
          match BC2.attempt (BC2.rawSeek (-BC2.rawOffset s1) 1) R s1 with
          | (s2, .ok (.error e)) => ({ s2 with readEnd := -1 }, .error e)
          | (s2, .ok (.ok _)) => ({ s2 with readEnd := -1 }, .ok ())
          | (s2, .error e) => (s2, .error e)
        else (s1, .ok ())) ∧
  (∀ (R : CH) (s s1 : BufS), BC2.flushUnlocked R s = (s1, .ok ()) → s1.readable = true →
    (BC2.flushRewind R s).1.crashed = false → (BC2.flushRewind R s).1.readEnd = -1)

theorem flushRewind_eq (R : CH) (s : BufS) :
    BC2.flushRewind R s =
      match BC2.flushUnlocked R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        if s1.readable then
          match BC2.attempt (BC2.rawSeek (-BC2.rawOffset s1) 1) R s1 with
          | (s2, .ok (.error e)) => ({ s2 with readEnd := -1 }, .error e)
          | (s2, .ok (.ok _)) => ({ s2 with readEnd := -1 }, .ok ())
          | (s2, .error e) => (s2, .error e)
        else (s1, .ok ()) := by
  simp only [BC2.flushRewind, BC2.bind_def]
  rcases BC2.flushUnlocked R s with ⟨s1, e | u⟩
  · rfl
  · simp only [BC2.get_apply]
    by_cases hr : s1.readable = true
    · simp only [hr, ite_true, BC2.bind_def]
      rcases BC2.attempt (BC2.rawSeek (-BC2.rawOffset s1) 1) R s1 with ⟨s2, e | e | v⟩ <;> rfl
    · simp [hr, BC2.pure_apply]

theorem flushRewindCSpec_proven : FlushRewindCSpec := by
  refine ⟨flushRewind_eq, ?_⟩
  intro R s s1 h hr hc
  rw [flushRewind_eq, h] at hc ⊢
  simp only [hr, ite_true] at hc ⊢
  unfold BC2.attempt at hc ⊢
  rcases hm : BC2.rawSeek (-BC2.rawOffset s1) 1 R s1 with ⟨s2, r⟩
  rw [hm] at hc
  dsimp only at hc ⊢
  by_cases h2 : s2.crashed = true
  · simp only [h2, ite_true] at hc ⊢
    rcases r with e | v <;> simp_all
  · simp only [h2, Bool.false_eq_true, ite_false] at hc ⊢
    rcases r with e | v <;> rfl

/-- `_io__Buffered_flush_impl` (bufferedio.c:934-949), the `flush()` of a `BufferedWriter` and
`BufferedRandom`, for every state, hook and handler:

1. before `__init__` succeeded or after `detach`, the `CHECK_INITIALIZED` `ValueError`
   (:940) with no call and no change;
2. with the buffer freed by `close()` (`IS_CLOSED` is then true with no call, gh-138720) and
   nothing buffered for reading, `ValueError('flush of closed file')` (:941) with no call;
3. otherwise `CHECK_CLOSED`'s outcome, then under the lock (`ENTER_BUFFERED`, a held lock is
   the re-entrant `RuntimeError` of `pyio-buffered-lock-discipline`)
   `buffered_flush_and_rewind_unlocked` (`FlushRewindCSpec`), whose failure propagates, and
   `None` (:943-946).

Wrong functions that fail: one that checks closed before `CHECK_INITIALIZED` (1, a detached
object says 'raw stream has been detached'); one that returns `raw.flush()`'s answer, as the
reader's `simple_flush` does (3, `None`); one that calls `raw.flush()` (3: the C writer's flush
does not, the raw log has only `write`/`seek`); one that flushes a closed object (2). -/
def FlushCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.ok = false → BC2.flush R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true → s.hasBuf = false → BC2.readahead s = 0 →
    BC2.flush R s = (s, .error (.valueError "flush of closed file"))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true →
    BC2.flush R s =
      match BC2.checkClosed "flush of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        match BC2.locked BC2.flushRewind R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok ()) => (s2, .ok .none))

theorem flushCSpec_proven : FlushCSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro R s hk
    unfold BC2.flush
    rw [BC2.bind_err (BC2.checkInit_err R s hk)]
  · intro R s hk hb hr
    unfold BC2.flush
    rw [BC2.bind_of_ok (BC2.checkInit_ok R s hk)]
    simp [BC2.checkClosed, BC2.isClosed, BC2.bind_def, BC2.get_apply, BC2.pure_apply, hb, hr,
      BC2.thr]
  · intro R s hk
    unfold BC2.flush
    rw [BC2.bind_of_ok (BC2.checkInit_ok R s hk)]
    simp only [BC2.bind_def]
    rcases BC2.checkClosed "flush of closed file" R s with ⟨s1, e | u⟩
    · rfl
    · dsimp only
      rcases BC2.locked BC2.flushRewind R s1 with ⟨s2, e | u⟩ <;> rfl

/-! ## The write path after a failed flush -/

/-- The state `_io_BufferedWriter_write_impl` makes after `_bufferedwriter_flush_unlocked`
failed with a `BlockingIOError` (bufferedio.c:2135-2145): the read buffer dropped
(a readable object), the unwritten bytes `buffer[write_pos:write_end]` moved to the start, and
`write_end`, `raw_pos`, `pos` lowered by `write_pos`, which becomes 0. -/
def shiftedState (s : BufS) : BufS :=
  let s0 := if s.readable then { s with readEnd := -1 } else s
  { s0 with
    buffer := writeAt s.buffer 0 (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat),
    writeEnd := s.writeEnd - s.writePos, rawPos := s.rawPos - s.writePos,
    pos := s.pos - s.writePos, writePos := 0 }

/-- What the write path does after `_bufferedwriter_flush_unlocked` failed with `e`
(bufferedio.c:2130-2166), for every state, every exception and every `b`:

1. `_buffered_check_blocking_error` (:769-781) tests the class of the exception object being
   raised (`PyErr_GivenExceptionMatches`, :773) through its MRO, changing nothing. The model
   knows an exception's MRO only for one the raw raised (`rawExc`); the write path clears
   `rawExc` before the flush (`writeLocked`), a re-entered operation's raw exceptions do not
   survive its callback (1b), and a raw exception ends the flush at once, so `rawExc` is set at
   the test only by the raw call whose exception is the one being raised: the test is about
   that object, not about an equal value. With `rawExc` clear (an exception the C code raised
   itself) only its own class counts (1a). Anything that is not a `BlockingIOError` propagates
   unchanged, with the state as the flush left it (:2133-2134) (1c);
3. a `BlockingIOError` (or an instance of a subclass, from `raw.write`), with the buffer
   allocated: the bytes are shifted (`shiftedState`); then, with
   `avail = buffer_size - (write_end - write_pos)`, `b` fits: it is appended and `len(b)` is
   returned, the exception cleared (:2148-2155); it does not fit and `avail >= 0`: the first
   `avail` bytes are appended and a new `BlockingIOError(errno, 'write could not complete without
   blocking', avail)` is raised (`_set_BlockingIOError`, :2157-2166, the XXX comment :2161-2163:
   a new error, not the flush's), so `characters_written` counts only the bytes of `b` taken
   into the buffer.

Scope: `_set_BlockingIOError`'s `errno` (:760-761) is the C thread's `errno` at that moment,
which nothing in the model or the harness determines: the statement holds for every value (the
token `errno`; the difftest prints it so). Its `PyErr_Clear` (:759) has no visible effect here:
`PyErr_SetObject` chains `__context__` to the exception being handled, not to the one being
raised (Python/errors.c), so the new error's `__context__` is the same either way.

The buffer freed by a re-entered `__init__` (the `NULL` accesses) and a negative `avail` (a
shrunk `buffer_size`) are the crash paths of `pyio-buffered-c-no-crash` and
`pyio-buffered-reentrant-init-size0`, outside 2 by its hypotheses.

Wrong functions that fail: one that re-raises the flush's `BlockingIOError` (2,
`characters_written` must be `avail`, a new exception); one that reports the bytes the flush
wrote, or `len(b)`, as `characters_written` (2); one that keeps the read buffer (2); one that
catches every `OSError` (1, an `OSError` propagates); one that tests the class name only
(1-2, a `raw.write` raising a `BlockingIOError` subclass counts). -/
def BlockedWriteCSpec : Prop :=
  (∀ (R : CH) (s : BufS) (e : PyExc), s.rawExc = none →
    BC2.checkBlocking e R s = (s, .ok (e.className == "BlockingIOError"))) ∧
  (∀ (c : RCall) (R : CH) (s : BufS), (BC2.callback c R s).1.rawExc = s.rawExc) ∧
  (∀ (R : CH) (s : BufS) (b : List Nat) (e : PyExc), (BC2.checkBlocking e R s).2 = .ok false →
    BC2.afterFlushErr b e R s = (s, .error e)) ∧
  (∀ (R : CH) (s : BufS) (b : List Nat) (e : PyExc), (BC2.checkBlocking e R s).2 = .ok true →
    s.hasBuf = true →
    let t := shiftedState s
    let avail := t.size - t.writeEnd
    BC2.afterFlushErr b e R s =
      if (b.length : Int) ≤ avail then
        ({ t with buffer := writeAt t.buffer t.writeEnd.toNat b, writeEnd := t.writeEnd + b.length, pos := t.pos + b.length },
          .ok (.int b.length))
      else if 0 ≤ avail then
        ({ t with buffer := writeAt t.buffer t.writeEnd.toNat (b.take avail.toNat), writeEnd := t.writeEnd + avail, pos := t.pos + avail },
          .error (BC2.blocking avail))
      else ({ t with crashed := true, corrupt := true }, .error crashErr))

theorem bufCopy_has (off n : Int) (R : CH) (s : BufS) (h : s.hasBuf = true) :
    BC2.bufCopy off n R s = (s, .ok ()) := by
  simp [BC2.bufCopy, BC2.bufPtr, h, BC2.bind_def, BC2.get_apply, BC2.nullAccess, BC2.pure_apply]

theorem blockedWriteCSpec_proven : BlockedWriteCSpec := by
  have hcb : ∀ (R : CH) (s : BufS) (e : PyExc),
      BC2.checkBlocking e R s = (s, .ok (e.className == "BlockingIOError" ||
        (match s.rawExc with
         | some (e', mro) => e' == e && mro.contains "BlockingIOError"
         | none => false))) := by
    intro R s e; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R s e h
    rw [hcb, h]
    simp
  · intro c R s
    unfold BC2.callback
    rcases hn : s.raw.enter c with ⟨r, h | op⟩
    · rfl
    · dsimp only
      rcases R op { s with raw := r } with ⟨s2, v⟩
      dsimp only
      split <;> rfl
  · intro R s b e h
    rw [hcb] at h
    unfold BC2.afterFlushErr
    rw [BC2.bind_of_ok (hcb R s e)]
    simp only [Except.ok.injEq] at h
    simp only [h, Bool.not_false, ite_true, BC2.thr]
  · intro R s b e h hb
    rw [hcb] at h
    simp only [Except.ok.injEq] at h
    unfold BC2.afterFlushErr
    rw [BC2.bind_of_ok (hcb R s e)]
    simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, BC2.bind_def, BC2.get_apply]
    by_cases hr : s.readable = true
    all_goals
      simp only [hr, ite_true, ite_false, Bool.false_eq_true, BC2.resetRead, BC2.mod, BC2.bind_def,
        BC2.get_apply, BC2.pure_apply]
      simp only [bufCopy_has, hb]
      simp only [BC2.mod, BC2.bind_def, BC2.get_apply, BC2.pure_apply, shiftedState, hr, ite_true,
        ite_false, Bool.false_eq_true]
      split
      · simp only [bufCopy_has, hb]; rfl
      · split
        · simp [BC2.corruptC, BC2.mod, BC2.bind_def, BC2.thr]
          rw [if_neg (by omega), hb]
        · simp only [bufCopy_has, hb, BC2.mod, BC2.bind_def, BC2.thr]
          rw [if_pos (by omega)]

/-! ## `next()` -/

/-- `next()` of the three types, for every state, hook and handler:

1. a `BufferedWriter` (no `tp_iternext` of its own: `iobase_iternext`, Modules/_io/iobase.c:689-703)
   raises `UnsupportedOperation('read')` from `_IOBase.readline`'s `self.read(1)`
   (iobase.c:569-677, bufferedio.c:166-172), with no `CHECK_INITIALIZED`, no call and no change;
2. a `BufferedReader` or `BufferedRandom` (`buffered_iternext`, bufferedio.c:1498-1538): the
   `CHECK_INITIALIZED` `ValueError` (:1504) with no call; otherwise `_buffered_readline(self, -1)`
   (:1513), whose failure propagates; an empty line raises `StopIteration` (:1531-1535); any other
   line is returned. This is the exact type's fast path (:1508-1515), and also a subclass whose
   `readline` is the inherited one (`_io__Buffered_readline_impl`, :1321-1326, the same steps);
3. a subclass that overrides `readline()` (the harness's `Raw.rlS` script), with no hooks:
   `self.readline()` by method lookup (:1516-1518), one logged call; its exception propagates; a
   non-bytes answer raises `OSError("readline() should have returned a bytes object, not
   '<type>'")` (:1519-1525); empty bytes `StopIteration`; other bytes are returned.

Wrong functions that fail: one that takes the fast path for a subclass (3: the override is not
called, and a non-bytes line is not refused); one that returns a non-bytes line (3, `_pyio`'s
`IOBase.__next__`); one that checks a writer's initialization (1: an uninitialized
writer raises `UnsupportedOperation('read')`, measured on 3.15.2 by the difftest); `_pyio`'s
writer message `'BufferedWriter.read() not supported'` (1); one that returns `b''` at the end
(2); one that reads with a limit (2: `-1`). -/
def IterNextCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.readable = false →
    BC2.stepOp .next R s = (s, .error (unsupportedOp "read"))) ∧
  (∀ (R : CH) (s : BufS), s.readable = true → s.ok = false →
    BC2.stepOp .next R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS), s.readable = true → s.ok = true → s.raw.rlS = [] →
    BC2.stepOp .next R s =
      match BC2.readlineRaw (-1) R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok []) => (s1, .error .stopIteration)
      | (s1, .ok l) => (s1, .ok (.bytes l))) ∧
  (∀ (R : CH) (s : BufS) (a : AStep) (t : List AStep), s.readable = true → s.ok = true →
    s.raw.hooks = [] → s.raw.rlS = a :: t →
    let r := ({ (s.raw.enter .readlineSelf).1 with rlS := t } : Raw).astep a
    BC2.stepOp .next R s =
      match r.2 with
      | .error e => ({ s with raw := r.1 }, .error e)
      | .ok (.obj (.bytes [])) => ({ s with raw := r.1 }, .error .stopIteration)
      | .ok (.obj (.bytes l)) => ({ s with raw := r.1 }, .ok (.bytes l))
      | .ok (.obj x) => ({ s with raw := r.1 },
          .error (osError s!"readline() should have returned a bytes object, not '{BC2.atomType x}'"))
      | .ok _ => ({ s with raw := r.1 },
          .error (osError "readline() should have returned a bytes object, not 'SelfRepr'")))

theorem enter_rlS (r : Raw) (c : RCall) : (r.enter c).1.rlS = r.rlS := by
  simp only [Raw.enter]

theorem iterNextCSpec_proven : IterNextCSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R s hr
    simp [BC2.stepOp, BC2.iternext, BC2.bind_def, BC2.get_apply, hr, BC2.thr]
  · intro R s hr hk
    simp only [BC2.stepOp, BC2.iternext, BC2.bind_def, BC2.get_apply, hr, Bool.not_true,
      Bool.false_eq_true, ite_false, BC2.pure_apply, BC2.checkInit_err R s hk]
  · intro R s hr hk hl
    simp only [BC2.stepOp, BC2.iternext, BC2.bind_def, BC2.get_apply, hr, Bool.not_true,
      Bool.false_eq_true, ite_false, BC2.pure_apply, BC2.checkInit_ok R s hk, hl, ite_true]
    rcases BC2.readlineRaw (-1) R s with ⟨s1, e | l⟩
    · rfl
    · cases l <;> simp [BC2.thr, BC2.pure_apply]
  · intro R s a t hr hk hh hl
    simp only [BC2.stepOp, BC2.iternext, BC2.bind_def, BC2.get_apply, hr, Bool.not_true,
      Bool.false_eq_true, ite_false, BC2.pure_apply, BC2.checkInit_ok R s hk, hl, reduceCtorEq]
    rw [BC2.callback_nohook _ R s hh]
    simp only [BC2.get_apply, enter_rlS, hl, BC2.mod, BC2.ofPy]
    rcases ({ (s.raw.enter .readlineSelf).1 with rlS := t } : Raw).astep a with ⟨r, e | v⟩
    · simp [BC2.bind_def, BC2.mod, BC2.ofPy, hr]
    · rcases v with x | _ | _ <;> (try rcases x with _ | _ | _ | l | _) <;> (try cases l) <;>
        simp [BC2.thr, BC2.pure_apply, BC2.bind_def, BC2.mod, BC2.ofPy, hr]

/-! ## `close()` -/

/-- `_io__Buffered_close_impl` (bufferedio.c:554-609, 3.15.2), with the `__context__` of what
it raises, for every state, hook and handler:

1. before `__init__` succeeded or after `detach`, the `CHECK_INITIALIZED` `ValueError` (:560)
   with no call and no change;
2. with the buffer already freed (a second `close()`), unlocked: `None` with no call and no
   change: `IS_CLOSED` (:565, changed in 3.15 by gh-138720 from `buffered_closed`, which asked
   `raw.closed`) is true when `self->buffer` is `NULL`;
3. otherwise, under the lock (`ENTER_BUFFERED`, :561-563), `closeHead`: `IS_CLOSED`, whose
   failure (or a refused lock) propagates with no `__context__` and whose true gives `None`
   (:566-571); false with `self->finalizing` set (the writable `_finalizing`, :2578, set by
   `iobase_finalize` at Modules/_io/iobase.c:319 or by any caller) calls
   `_io__Buffered__dealloc_warn_impl(self, self)` (:573-579, `DeallocWarnCSpec` with `source`
   the object itself), whose outcome is dropped (6); then the type's `flush()` with the lock
   dropped (`_PyFile_Flush`, :581-582), whatever it raises is kept, and the rest (`closeTail`)
   runs under the lock again (:583-585);
4. `closeTail fl` with an attached raw that has no hooks: one call `raw.close()` (:591), the
   buffer freed (:593-596), `read_end = pos = 0` (:603-604), and the result `closeChain fl res`;
5. `closeChain`: a flush failure `e1` and a `raw.close()` failure `e2` raise `e2` with
   `__context__` `e1` (`_PyErr_ChainExceptions1`, :598-601); a flush failure alone is raised
   itself, `raw.close()`'s answer dropped (:600); `raw.close()`'s failure alone is raised with no
   context; with neither, the object `raw.close()` returned (:608), not `None`.

`_pyio`'s `close()` (Lib/_pyio.py:813-819) returns `None`: the twin disagreement is the
refuted `pyio-buffered-c-close-twin` (bug `pyio-iobase-exit-returns-close-result`).

Wrong functions that fail: the 3.14 body, `buffered_closed` at 3.14.7:556 (2: it would call
`raw.closed`); one that ignores `_finalizing` (6: `raw._dealloc_warn(self)` is called), or warns
when closed already (6), or passes another `source` (6);
`_pyio`'s `None` (5, `raw.close()` returning 1 gives 1); dropping the flush failure when
`raw.close()` raised too, or chaining the other way round (5, `__context__`); skipping
`raw.close()` after a failed flush (4: it always runs); keeping the buffer (4, `hasBuf`). -/
def CloseCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.ok = false → BC2.closeK R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true → s.hasBuf = false → s.locked = false → s.crashed = false →
    BC2.closeK R s = (s, .ok (.ok .none))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true →
    BC2.closeK R s =
      match BC2.locked BC2.closeHead R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok (.error e)) => (s1, .error e)
      | (s1, .ok (.ok true)) => (s1, .ok (.ok .none))
      | (s1, .ok (.ok false)) =>
        match BC2.attempt BC2.flushMethod R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok fl) => BC2.locked (BC2.closeTail fl) R s2) ∧
  (∀ (R : CH) (s : BufS) (fl : Py Val), s.rawNull = false → s.raw.hooks = [] →
    BC2.closeTail fl R s =
      ({ s with raw := ((s.raw.enter .close).1.closeV).1, hasBuf := false, readEnd := 0, pos := 0 },
        .ok (BC2.closeChain fl ((s.raw.enter .close).1.closeV).2))) ∧
  (∀ (e1 e2 : PyExc) (v : Val) (a : Atom),
    BC2.closeChain (.error e1) (.error e2) = .error { e := e2, ctx := some e1 } ∧
    BC2.closeChain (.error e1) (.ok a) = .error { e := e1 } ∧
    BC2.closeChain (.ok v) (.error e2) = .error { e := e2 } ∧
    BC2.closeChain (.ok v) (.ok a) = .ok (.atom a)) ∧
  (∀ (R : CH) (s : BufS),
    BC2.closeHead R s =
      match BC2.attempt BC2.isClosed R s with
      | (s1, .ok (.ok false)) =>
        if s1.finalizing then
          match BC2.deallocWarn none R s1 with
          | (s2, .ok _) => (s2, .ok (.ok false))
          | (s2, .error e) => (s2, .error e)
        else (s1, .ok (.ok false))
      | p => p)

theorem closeK_eq (R : CH) (s : BufS) (hk : s.ok = true) :
    BC2.closeK R s =
      match BC2.locked BC2.closeHead R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok (.error e)) => (s1, .error e)
      | (s1, .ok (.ok true)) => (s1, .ok (.ok .none))
      | (s1, .ok (.ok false)) =>
        match BC2.attempt BC2.flushMethod R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok fl) => BC2.locked (BC2.closeTail fl) R s2 := by
  unfold BC2.closeK
  rw [BC2.bind_of_ok (BC2.checkInit_ok R s hk)]
  simp only [BC2.bind_def]
  rcases BC2.locked BC2.closeHead R s with ⟨s1, e | e | c⟩
  · rfl
  · rfl
  · cases c
    · dsimp only
      rw [BC2.bind_def]
      rcases BC2.attempt BC2.flushMethod R s1 with ⟨s2, e | fl⟩ <;> rfl
    · rfl

theorem closeCSpec_proven : CloseCSpec := by
  refine ⟨?_, ?_, closeK_eq, ?_, ?_, ?_⟩
  · intro R s hk
    unfold BC2.closeK
    rw [BC2.bind_err (BC2.checkInit_err R s hk)]
  · intro R s hk hb hl hc
    rw [closeK_eq R s hk]
    have hL : BC2.locked BC2.closeHead R s = (s, .ok (.ok true)) := by
      unfold BC2.locked
      rw [BC2.bind_of_ok (BC2.enter_free R s hl)]
      simp [BC2.bind_def, BC2.get_apply, BC2.attempt, BC2.isClosed, hb, BC2.pure_apply, hc,
        BC2.leave, BC2.mod, BC2.ofPy, BC2.closeHead]
      cases s; simp_all
    rw [hL]
  · intro R s fl hd hh
    unfold BC2.closeTail
    rw [BC2.bind_of_ok (BC2.onRaw_nohook _ _ R s hd hh)]
    rfl
  · intro e1 e2 v a
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro R s
    unfold BC2.closeHead
    simp only [BC2.bind_def]
    rcases BC2.attempt BC2.isClosed R s with ⟨s1, e | e | c⟩
    · rfl
    · rfl
    · cases c
      · dsimp only
        rw [BC2.bind_of_ok (BC2.get_apply R s1)]
        cases hf : s1.finalizing
        · simp [BC2.pure_apply]
        · simp only [ite_true, BC2.bind_def]
          rcases BC2.deallocWarn none R s1 with ⟨s2, e | v⟩ <;> rfl
      · rfl

/-- The results of the operations of a run that finished. -/
def outResults {σ : Type} : Outcome σ → Option (List (Py Val))
  | .done _ rs => some rs
  | _ => none

/-- The C and `_pyio` `close()` agree: for every buffered object over the same raw stream, the
same result. Refuted: `raw.close()` returning `1` makes the C `close()` of a `BufferedReader`
return `1` (`CloseCSpec` 4-5), `_pyio`'s `None` (Lib/_pyio.py:813-819). -/
def CloseTwins : Prop := ∀ (raw : Raw),
  outResults (runC 0 raw 8 [.close]) = outResults (runP 0 raw 8 [.close])

/-- A reader over `b'x'` whose `close()` returns `1`. -/
def closeOneRaw : Raw := { plainRaw [120] with closeRet := .int 1 }

theorem closeTwins_refuted : ¬CloseTwins := by
  intro h
  exact absurd (h closeOneRaw) (by decide +kernel)

end PyLean.PyIO
