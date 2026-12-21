import PyLean.PyIO.BufCFlush

/-!
Whole-body statements for the last rows of `Modules/_io/bufferedio.c` (3.15.2) over the C
model `BC2` (`PyIO/BufC.lean`): `_set_BlockingIOError`, `_io__Buffered_seek_impl`,
`_io__Buffered_truncate_impl`.
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

/-! ## `_set_BlockingIOError` -/

/-- The object `_set_BlockingIOError(msg, written)` raises, for `errno` `eno`: exactly a
`BlockingIOError` with `args == (eno, msg, written)`, `errno == eno`, `strerror == msg`,
`filename` and `filename2` `None`, and `characters_written == written`. -/
def blockingObj (eno : Int) (msg : String) (written : Int) : BC2.OSErrObj :=
  { tp := "BlockingIOError", args := [.int eno, .str msg, .int written], myerrno := .int eno,
    strerror := .str msg, filename := .none, filename2 := .none, written := written }

/-- `_set_BlockingIOError(msg, written)` (bufferedio.c:755-765), whose body is
`PyObject_CallFunction(PyExc_BlockingIOError, "isn", errno, msg, written)` (`OSError_new` of
Objects/exceptions.c:2204-2269 with `oserror_parse_args` and `oserror_init`), for every C
`errno` `eno`, every message and every `Py_ssize_t` `written` (a type invariant of the
parameter):

1. the constructor succeeds with `blockingObj eno msg written`: the type is exactly
   `BlockingIOError` for every `errno` (the `errnomap` lookup of :2228-2237 is only for
   `OSError` itself), the third argument is a number so it becomes `written` and not
   `filename` (:2137-2144), and `args` keeps all three items;
2. `characters_written` is `written`, except for `written == -1`, the "unset" value of
   `OSError_written_get` (Objects/exceptions.c:2437-2440), which raises
   `AttributeError('characters_written')`;
3. what the model raises (`BC2.blocking`, used by the flush loop and the write path) is that
   object as the difftest prints it, for every `errno` (the rendering does not read it);
4. for every `written >= 0` (all call sites: 0, `avail` and `written` at :2048-2049,
   :2164-2165, :2201-2202 are counts) that is `BlockingIOError` with message
   `errno|write could not complete without blocking|<written>` (`blockingMsg`).

Wrong functions that fail: `OSError(errno, msg, written)` (1: type `OSError` for `errno` 0, and
`written` becomes `filename` with `args` cut to two items); a constant `written` such as 0
(1, 4 with `written = 4`); `BlockingIOError(errno, msg)` with no count (1: `args` has two
items, `characters_written` unset, 2); passing the count as a `str` (1: a `str` is not a
number, so it is stored as `filename`). -/
def SetBlockingCSpec : Prop :=
  (∀ (eno : Int) (msg : String) (w : Int), InSsize w →
    BC2.setBlockingIOError eno msg w = .ok (blockingObj eno msg w)) ∧
  (∀ (eno : Int) (msg : String) (w : Int), InSsize w →
    (blockingObj eno msg w).charactersWritten =
      if w = -1 then .error (.named "AttributeError" "characters_written") else .ok w) ∧
  (∀ (eno w : Int), InSsize w →
    BC2.blocking w = (blockingObj eno BC2.blockingMsg w).render) ∧
  (∀ (w : Int), 0 ≤ w → InSsize w →
    BC2.blocking w = .named "BlockingIOError" s!"errno|{BC2.blockingMsg}|{w}")

theorem setBlocking_eq (eno : Int) (msg : String) (w : Int) (hw : InSsize w) :
    BC2.setBlockingIOError eno msg w = .ok (blockingObj eno msg w) := by
  simp [BC2.setBlockingIOError, BC2.oserrorNew, BC2.OArg.isNumber, BC2.oargAsSsize, hw,
    blockingObj]

theorem setBlockingCSpec_proven : SetBlockingCSpec := by
  refine ⟨setBlocking_eq, ?_, ?_, ?_⟩
  · intro eno msg w _
    rfl
  · intro eno w hw
    unfold BC2.blocking
    rw [setBlocking_eq 0 _ w hw]
    rfl
  · intro w h0 hw
    have h1 : w ≠ -1 := by omega
    unfold BC2.blocking
    rw [setBlocking_eq 0 _ w hw]
    simp [BC2.OSErrObj.render, BC2.OSErrObj.charactersWritten, blockingObj, h1] <;> rfl

/-- A concrete check of the wrong function `OSError(0, msg, 5)`: the same constructor model
gives type `OSError`, `filename` 5, `args` cut to two items and no count. -/
theorem oserror_not_blocking :
    BC2.oserrorNew BC2.linuxErrnomap "OSError" [.int 0, .str BC2.blockingMsg, .int 5] =
      .ok { tp := "OSError", args := [.int 0, .str BC2.blockingMsg], myerrno := .int 0,
            strerror := .str BC2.blockingMsg, filename := .int 5, filename2 := .none,
            written := -1 } := by
  rfl

/-! ## `_io__Buffered_seek_impl` -/

/-- `PyNumber_AsOff_t(targetobj, PyExc_ValueError)` of each kind of object. -/
def asOffOut (a : Atom) : Py Int :=
  match a with
  | .int v => if InSsize v then .ok v else .error (.valueError "cannot fit 'int' into an offset-sized integer")
  | .bool b => .ok (if b then 1 else 0)
  | .none => .error (.typeError "'NoneType' object cannot be interpreted as an integer")
  | .bytes _ => .error (.typeError "'bytes' object cannot be interpreted as an integer")
  | .str _ => .error (.typeError "'str' object cannot be interpreted as an integer")

/-- The offset into the buffer of the in-buffer path (bufferedio.c:1413-1416), in `Py_off_t`,
`current` being `abs_pos`. -/
def seekOff (s : BufS) (t w : Int) : Int :=
  if w = 0 then BC2.offWrap (t - BC2.offWrap (s.absPos - BC2.rawOffset s)) else t

/-- What the in-buffer path returns (bufferedio.c:1420-1424): `current - avail + offset` in
`Py_off_t`, clamped at 0. -/
def seekFastRes (s : BufS) (t w : Int) : Int :=
  let r := BC2.offWrap (BC2.offWrap (s.absPos - BC2.readahead s) + seekOff s t w)
  if r < 0 then 0 else r

/-- The raw target of the locked path (bufferedio.c:1441-1442): `target - RAW_OFFSET` in
`Py_off_t` for `whence` 1. -/
def seekRawTarget (s : BufS) (t w : Int) : Int :=
  if w = 1 then BC2.offWrap (t - BC2.rawOffset s) else t

/-- `_io__Buffered_seek_impl` (bufferedio.c:1361-1454), for every state, target object,
`whence`, hook and handler:

1. before `__init__` succeeded or after `detach`, the `CHECK_INITIALIZED` `ValueError` (:1368)
   with no call and no change;
2. on an initialized object, a `whence` other than 0, 1, 2, `SEEK_DATA` (3) and `SEEK_HOLE`
   (4) raises `ValueError('whence value <w> unsupported')` (:1373-1384) with no call, before
   the closed check;
3. otherwise `CHECK_CLOSED` (:1386), `_PyIOBase_check_seekable` (:1388-1391), the target
   conversion (:1393-1395), the unlocked in-buffer path, and only when that declines the
   locked path under `ENTER_BUFFERED`/`LEAVE_BUFFERED` (`pyio-buffered-lock-discipline`),
   each failure propagating;
4. the target conversion (`PyNumber_AsOff_t`, Modules/_io/_iomodule.c:525-563): an int in
   `Py_off_t` is itself, out of it `ValueError("cannot fit 'int' into an offset-sized
   integer")`, a `bool` its int, `None`/`bytes`/`str` the `TypeError` of `__index__`, with no
   call and no change;
5. the in-buffer path, for every state whose `abs_pos` is set (it is never -1: it is only
   assigned positions `>= 0`, :800, :833, and incremented): for `whence` 0 or 1 on a readable
   object with `READAHEAD > 0`, when the offset `seekOff` (`target - (abs_pos - RAW_OFFSET)`
   in `Py_off_t` for 0, `target` for 1) lies in `[-pos, READAHEAD]`, `pos` moves by it and
   `seekFastRes` (`abs_pos - READAHEAD + offset` in `Py_off_t`, clamped at 0) is returned
   with no call and nothing else changed; otherwise nothing changes and the locked path runs;
6. the locked path: a writable object's `_bufferedwriter_flush_unlocked` (FlushUnlockedCSpec)
   first, whose failure propagates; then `_buffered_raw_seek(seekRawTarget, whence)` (`target
   - RAW_OFFSET` in `Py_off_t` for `whence` 1, read after the flush), whose failure
   propagates (RawPosSpec); on success `raw_pos = -1`, a readable object's read buffer is
   dropped (`read_end = -1`), and the raw's position is returned;
7. `_PyIOBase_check_seekable(state, raw, Py_True)` with an attached raw and no hooks: one call
   `raw.seekable()`, whose exception propagates; any answer but `True` itself raises
   `UnsupportedOperation('File or stream is not seekable.')`.

Wrong functions that fail: checking `closed` before `whence` (2: a closed object's `seek(0,
7)` says 'whence value 7 unsupported'); refusing `SEEK_DATA`/`SEEK_HOLE` (2); the in-buffer
path for `whence` 2 (5 requires 0 or 1); an in-buffer seek that calls the raw or takes the
lock (5: no change but `pos`); not clamping at 0 (5); a locked path that keeps the read
buffer (6); computing `target - RAW_OFFSET` in unbounded integers (6: `seek(-2**63, 1)` on a
reader with 7 bytes read ahead asks `raw.seek(2**63 - 7, 1)`, `seekRawTarget_wrap`); accepting
a truthy non-`True` `seekable()` (7). -/
def SeekCSpec : Prop :=
  (∀ (R : CH) (s : BufS) (t : Atom) (w : Int), s.ok = false →
    BC2.seek t w R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS) (t : Atom) (w : Int), s.ok = true → BC2.whenceBad w = true →
    BC2.seek t w R s = (s, .error (.valueError s!"whence value {w} unsupported"))) ∧
  (∀ (w : Int), BC2.whenceBad w = true ↔ ¬(w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4)) ∧
  (∀ (R : CH) (s : BufS) (t : Atom) (w : Int), s.ok = true → BC2.whenceBad w = false →
    BC2.seek t w R s =
      match BC2.checkClosed "seek of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        match BC2.checkRawSeekable R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok ()) =>
          match asOffOut t with
          | .error e => (s2, .error e)
          | .ok tg =>
            match BC2.seekFast tg w R s2 with
            | (s3, .error e) => (s3, .error e)
            | (s3, .ok (some v)) => (s3, .ok (.int v))
            | (s3, .ok none) => BC2.locked (BC2.seekSlow tg w) R s3) ∧
  (∀ (R : CH) (s : BufS) (t : Atom), BC2.asOffObj t R s = (s, asOffOut t)) ∧
  (∀ (R : CH) (s : BufS) (t w : Int), s.absPos ≠ -1 →
    BC2.seekFast t w R s =
      if (w = 0 ∨ w = 1) ∧ s.readable = true ∧ 0 < BC2.readahead s ∧
          -s.pos ≤ seekOff s t w ∧ seekOff s t w ≤ BC2.readahead s then
        ({ s with pos := s.pos + seekOff s t w }, .ok (some (seekFastRes s t w)))
      else (s, .ok none)) ∧
  (∀ (R : CH) (s : BufS) (t w : Int),
    BC2.seekSlow t w R s =
      match (if s.writable then BC2.flushUnlocked R s else (s, .ok ())) with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        match BC2.rawSeek (seekRawTarget s1 t w) w R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok n) =>
          (if s2.readable then { s2 with rawPos := -1, readEnd := -1 } else { s2 with rawPos := -1 },
           .ok (.int n))) ∧
  (∀ (R : CH) (s : BufS), s.rawNull = false → s.raw.hooks = [] →
    let r := (s.raw.enter .seekable).1.inquire ((s.raw.enter .seekable).1.canSeek)
    BC2.checkRawSeekable R s =
      match r.2 with
      | .error e => ({ s with raw := r.1 }, .error e)
      | .ok a => if a = .bool true then ({ s with raw := r.1 }, .ok ())
        else ({ s with raw := r.1 }, .error (unsupportedOp "File or stream is not seekable.")))

namespace BC2

theorem asOffObj_eq (R : CH) (s : BufS) (t : Atom) : asOffObj t R s = (s, asOffOut t) := by
  cases t with
  | int v => by_cases h : InSsize v <;> simp [asOffObj, asOff, asOffOut, h, thr, pure_apply]
  | bool b => rfl
  | none => rfl
  | bytes _ => rfl
  | str _ => rfl

theorem seekFast_eq (R : CH) (s : BufS) (t w : Int) (ha : s.absPos ≠ -1) :
    seekFast t w R s =
      if (w = 0 ∨ w = 1) ∧ s.readable = true ∧ 0 < readahead s ∧
          -s.pos ≤ seekOff s t w ∧ seekOff s t w ≤ readahead s then
        ({ s with pos := s.pos + seekOff s t w }, .ok (some (seekFastRes s t w)))
      else (s, .ok none) := by
  unfold seekFast
  by_cases hw : (w = 0 ∨ w = 1) ∧ s.readable = true
  · by_cases hr : 0 < readahead s
    · by_cases ho : -s.pos ≤ seekOff s t w ∧ seekOff s t w ≤ readahead s
      · rw [if_pos ⟨hw.1, hw.2, hr, ho⟩]
        simp only [seekOff] at ho
        simp [bind_def, get_apply, pure_apply, mod, hw, ha, hr, ho, seekFastRes, seekOff]
        rfl
      · rw [if_neg (fun h => ho ⟨h.2.2.2.1, h.2.2.2.2⟩)]
        simp only [seekOff] at ho
        simp [bind_def, get_apply, pure_apply, mod, hw, ha, hr, ho]
    · rw [if_neg (fun h => hr h.2.2.1)]
      simp [bind_def, get_apply, pure_apply, mod, hw, ha, hr]
  · rw [if_neg (fun h => hw ⟨h.1, h.2.1⟩)]
    simp [bind_def, get_apply, pure_apply, hw]

theorem seekSlow_eq (R : CH) (s : BufS) (t w : Int) :
    seekSlow t w R s =
      match (if s.writable then flushUnlocked R s else (s, .ok ())) with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        match rawSeek (if w = 1 then offWrap (t - rawOffset s1) else t) w R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok n) =>
          (if s2.readable then { s2 with rawPos := -1, readEnd := -1 } else { s2 with rawPos := -1 },
           .ok (.int n)) := by
  unfold seekSlow
  by_cases hw : s.writable = true
  · simp only [bind_def, get_apply, hw, ite_true]
    rcases flushUnlocked R s with ⟨s1, e | u⟩
    · rfl
    · show (do let s ← get
               let target := if w = 1 then offWrap (t - rawOffset s) else t
               let n ← rawSeek target w
               mod fun s => { s with rawPos := -1 }
               let s ← get
               if s.readable then resetRead
               pure (Val.int n) : BM Val) R s1 = _
      simp only [bind_def, get_apply]
      rcases rawSeek (if w = 1 then offWrap (t - rawOffset s1) else t) w R s1 with ⟨s2, e | n⟩
      · rfl
      · by_cases hr : s2.readable = true <;> simp [hr, bind_def, mod, resetRead, get_apply, pure_apply]
  · simp only [bind_def, get_apply, hw, Bool.false_eq_true, ite_false, pure_apply]
    rcases rawSeek (if w = 1 then offWrap (t - rawOffset s) else t) w R s with ⟨s2, e | n⟩
    · rfl
    · by_cases hr : s2.readable = true <;> simp [hr, bind_def, mod, resetRead, get_apply, pure_apply]

theorem whence_iff (w : Int) : BC2.whenceBad w = true ↔ ¬(w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) := by
  unfold whenceBad
  by_cases h0 : w < 0 <;> by_cases h2 : 2 < w <;> by_cases h3 : w = 3 <;> by_cases h4 : w = 4 <;>
    simp [h0, h2, h3, h4] <;> omega

end BC2

theorem seekCSpec_proven : SeekCSpec := by
  refine ⟨?_, ?_, ?_, ?_, BC2.asOffObj_eq, BC2.seekFast_eq, BC2.seekSlow_eq, ?_⟩
  · intro R s t w hk
    unfold BC2.seek
    rw [BC2.bind_err (BC2.checkInit_err R s hk)]
  · intro R s t w hk hb
    unfold BC2.seek
    rw [BC2.bind_of_ok (BC2.checkInit_ok R s hk)]
    simp [hb, BC2.bind_def, BC2.thr]
  · exact BC2.whence_iff
  · intro R s t w hk hb
    unfold BC2.seek
    rw [BC2.bind_of_ok (BC2.checkInit_ok R s hk)]
    simp only [hb, Bool.false_eq_true, ite_false, BC2.bind_def, BC2.pure_apply]
    rcases BC2.checkClosed "seek of closed file" R s with ⟨s1, e | u⟩
    · rfl
    · dsimp only
      rcases BC2.checkRawSeekable R s1 with ⟨s2, e | u⟩
      · rfl
      · dsimp only
        rw [BC2.asOffObj_eq]
        rcases asOffOut t with e | tg
        · rfl
        · dsimp only
          rcases BC2.seekFast tg w R s2 with ⟨s3, e | (_ | v)⟩ <;> rfl
  · intro R s hd hh
    unfold BC2.checkRawSeekable
    rw [BC2.bind_def, BC2.inquiry_nohook _ _ R s hd hh]
    rcases ((s.raw.enter .seekable).1.inquire ((s.raw.enter .seekable).1.canSeek)) with ⟨r, e | a⟩
    · rfl
    · by_cases ha : a = .bool true <;> simp [BC2.checkInq, ha, BC2.thr, BC2.pure_apply]

/-- `seek(-2**63, 1)` on a reader with 7 bytes read ahead (`RAW_OFFSET = 7`): `target -=
RAW_OFFSET` (bufferedio.c:1442) wraps, so the raw is asked to seek by `2**63 - 7`, not by
`-2**63 - 7`. -/
theorem seekRawTarget_wrap (s : BufS) (h : BC2.rawOffset s = 7) :
    seekRawTarget s (-2 ^ 63) 1 = 2 ^ 63 - 7 := by
  simp [seekRawTarget, h, BC2.offWrap]

/-- `seek(p, 1)` after `read(k)` on a `BufferedReader` over a raw holding `d`. -/
def readerSeekRel (c : Bool) (d : List Nat) (size : Int) (k : Nat) (p : Int) : Py Val :=
  let ops := [BfOp.read (some k), .seek p 1]
  if c then lastResult (runC 0 (plainRaw d) size ops) else lastResult (runP 0 (plainRaw d) size ops)

/-- Twin agreement: `io.BufferedReader` and `_pyio.BufferedReader` give the same result for a
relative `seek(p, 1)` after `read(k)`, for every contents, buffer size, read length and
target (the only hypothesis is the constructor's `size > 0`). -/
def ReaderSeekRelTwins : Prop := ∀ (d : List Nat) (size : Int) (k : Nat) (p : Int), size > 0 →
  readerSeekRel true d size k p = readerSeekRel false d size k p

/-- Refuted by `p = -2**63` after `read(1)` of a 10-byte raw at buffer size 8: C asks
`raw.seek(2**63 - 7, 1)` (`target - RAW_OFFSET` wraps in `Py_off_t`), so the raw answers
`2**63 + 1` and `_buffered_raw_seek` raises `ValueError("cannot fit 'int' into an
offset-sized integer")`; `_pyio` asks `raw.seek(-2**63 - 7, 1)` in Python ints, which the raw
refuses with its own `ValueError('bad seek')`. -/
theorem readerSeekRelTwins_refuted : ¬ReaderSeekRelTwins := by
  intro h
  exact absurd (h [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] 8 1 (-2 ^ 63) (by decide)) (by decide +kernel)

/-- The narrowed twin: on an initialized object, `io` and `_pyio` refuse exactly the same
`whence` values (`_pyio`'s `valid_seek_flags`, Lib/_pyio.py:21-24 on Linux, against
bufferedio.c:1373-1384), both with `ValueError` and with no call and no change (C after
`CHECK_INITIALIZED`, `_pyio` first of all); the messages differ ('whence value <w>
unsupported' against 'invalid whence value'). -/
def SeekWhenceTwins : Prop :=
  (∀ w : Int, BC2.whenceBad w = !BP2.validWhence w) ∧
  (∀ (R : CH) (s : BufS) (t : Atom) (w : Int), s.ok = true → BP2.validWhence w = false →
    BC2.seek t w R s = (s, .error (.valueError s!"whence value {w} unsupported"))) ∧
  (∀ (R : PH) (p : BufP) (t w : Int), BP2.validWhence w = false →
    BP2.seek t w R p = (p, .error (.valueError "invalid whence value")))

theorem whenceBad_valid : ∀ w : Int, BC2.whenceBad w = !BP2.validWhence w := by
  intro w
  unfold BC2.whenceBad BP2.validWhence
  by_cases h0 : w = 0
  · subst h0; decide
  by_cases h1 : w = 1
  · subst h1; decide
  by_cases h2 : w = 2
  · subst h2; decide
  by_cases h3 : w = 3
  · subst h3; decide
  by_cases h4 : w = 4
  · subst h4; decide
  have e0 : (w == 0) = false := by simp [h0]
  have e1 : (w == 1) = false := by simp [h1]
  have e2 : (w == 2) = false := by simp [h2]
  have e3 : (w == 3) = false := by simp [h3]
  have e4 : (w == 4) = false := by simp [h4]
  have n3 : (w != 3) = true := by simp [h3]
  have n4 : (w != 4) = true := by simp [h4]
  have : (decide (w < 0) || decide (2 < w)) = true := by
    rcases (show w < 0 ∨ 2 < w by omega) with h | h <;> simp [h]
  rw [e0, e1, e2, e3, e4, n3, n4, this]; rfl

theorem seekWhenceTwins_proven : SeekWhenceTwins := by
  have hb := whenceBad_valid
  refine ⟨hb, ?_, ?_⟩
  · intro R s t w hk hv
    exact seekCSpec_proven.2.1 R s t w hk (by rw [hb, hv]; rfl)
  · intro R p t w hv
    simp [BP2.seek, hv, BP2.bind_def, BP2.thr]

/-! ## `_io__Buffered_truncate_impl` -/

/-- `_io__Buffered_truncate_impl` (bufferedio.c:1464-1495), for every state, `pos`, hook and
handler:

1. before `__init__` succeeded or after `detach`, the `CHECK_INITIALIZED` `ValueError` (:1470)
   with no call and no change;
2. otherwise `CHECK_CLOSED` (:1471), whose failure propagates; then a `BufferedReader` (not
   writable) raises `UnsupportedOperation('truncate')` (:1472-1475) with no further call;
   a writer or random runs the rest under the lock (:1476-1494, `pyio-buffered-lock-discipline`);
3. under the lock, `buffered_flush_and_rewind_unlocked` (FlushRewindCSpec) first, whose failure
   propagates and stops it;
4. then, for a live process with an attached raw that has no hooks: exactly one call
   `raw.truncate(pos)` with `pos` as given (`None` is passed as `None`), whose exception
   propagates; on success exactly one call `raw.tell()`, whose outcome (`rawPosOutcome`:
   `abs_pos` reset on a valid position, an exception's MRO recorded) is kept in the state but
   whose failure is cleared, and the result is the object `raw.truncate` returned.

Wrong functions that fail: truncating before the flush (3: the log has the writes first);
returning the new position or `raw.tell()`'s answer (4: a raw whose `truncate` answers 7
gives 7); not asking `raw.tell()` afterwards (4); propagating that `tell()`'s failure (4: a
`tell` that raises after a successful truncate still gives `truncate`'s answer); letting a
reader truncate (2); asking `raw.tell()` first to fill in `pos = None`, as `_pyio`'s
`BufferedWriter.truncate` does (4: C passes `None`). -/
def TruncateCSpec : Prop :=
  (∀ (R : CH) (s : BufS) (p : Option Int), s.ok = false →
    BC2.truncate p R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS) (p : Option Int), s.ok = true →
    BC2.truncate p R s =
      match BC2.checkClosed "truncate of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        if s1.writable then BC2.locked (BC2.truncateLocked p) R s1
        else (s1, .error (unsupportedOp "truncate"))) ∧
  (∀ (R : CH) (s : BufS) (p : Option Int),
    BC2.truncateLocked p R s =
      match BC2.flushRewind R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) => BC2.truncateRaw p R s1) ∧
  (∀ (R : CH) (s : BufS) (p : Option Int), s.crashed = false → s.rawNull = false →
    s.raw.hooks = [] →
    BC2.truncateRaw p R s =
      let r := (s.raw.enter (.truncate p)).1.truncate p
      match r.2 with
      | .error e => ({ s with raw := r.1 }, .error e)
      | .ok v =>
        let s2 : BufS := { s with raw := r.1 }
        let q := (s2.raw.enter .tell).1.tell
        ((rawPosOutcome s2 q.1 q.2).1, .ok (.int v)))

theorem rawPosOutcome_crashed (s : BufS) (r : Raw) (a : Py IRes) :
    (rawPosOutcome s r a).1.crashed = s.crashed := by
  unfold rawPosOutcome
  rcases a with e | (n | _)
  · rfl
  · by_cases h1 : InSsize n <;> by_cases h2 : n < 0 <;> simp [h1, h2]
  · rfl

theorem raw_truncate_hooks (r : Raw) (p : Option Int) : (r.truncate p).1.hooks = r.hooks := by
  unfold Raw.truncate
  dsimp only
  repeat' (first | rfl | split)

theorem truncateRaw_eq (R : CH) (s : BufS) (p : Option Int) (hc : s.crashed = false)
    (hd : s.rawNull = false) (hh : s.raw.hooks = []) :
    BC2.truncateRaw p R s =
      let r := (s.raw.enter (.truncate p)).1.truncate p
      match r.2 with
      | .error e => ({ s with raw := r.1 }, .error e)
      | .ok v =>
        let s2 : BufS := { s with raw := r.1 }
        let q := (s2.raw.enter .tell).1.tell
        ((rawPosOutcome s2 q.1 q.2).1, .ok (.int v)) := by
  unfold BC2.truncateRaw
  rw [BC2.bind_def, BC2.onRaw_nohook _ _ R s hd hh]
  have hh2 : ((s.raw.enter (.truncate p)).1.truncate p).1.hooks = [] := by
    rw [raw_truncate_hooks, BC2.enter_tick]; exact hh
  generalize hr : (s.raw.enter (.truncate p)).1.truncate p = r at hh2 ⊢
  rcases r with ⟨r, e | v⟩
  · rfl
  · dsimp only
    simp only [BC2.bind_def, BC2.attempt]
    rw [rawTell_nohook R { s with raw := r } hd hh2]
    have hc2 := rawPosOutcome_crashed { s with raw := r } (((({ s with raw := r } : BufS).raw.enter .tell).1.tell).1)
      (((({ s with raw := r } : BufS).raw.enter .tell).1.tell).2)
    rcases ho : rawPosOutcome { s with raw := r } (((({ s with raw := r } : BufS).raw.enter .tell).1.tell).1)
        (((({ s with raw := r } : BufS).raw.enter .tell).1.tell).2) with ⟨s3, x⟩
    rw [ho] at hc2
    simp only at hc2
    simp [hc2, hc, BC2.pure_apply]

theorem truncateCSpec_proven : TruncateCSpec := by
  refine ⟨?_, ?_, ?_, truncateRaw_eq⟩
  · intro R s p hk
    unfold BC2.truncate
    rw [BC2.bind_err (BC2.checkInit_err R s hk)]
  · intro R s p hk
    unfold BC2.truncate
    rw [BC2.bind_of_ok (BC2.checkInit_ok R s hk)]
    simp only [BC2.bind_def]
    rcases BC2.checkClosed "truncate of closed file" R s with ⟨s1, e | u⟩
    · rfl
    · simp only [BC2.get_apply]
      by_cases hw : s1.writable = true
      · simp [hw, BC2.pure_apply]
      · simp [hw, BC2.thr, BC2.bind_def]
  · intro R s p
    unfold BC2.truncateLocked
    rw [BC2.bind_def]
    rcases BC2.flushRewind R s with ⟨s1, e | u⟩ <;> rfl

end PyLean.PyIO
