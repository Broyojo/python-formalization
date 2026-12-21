import PyLean.PyIO.BufCFlush
import PyLean.PyIO.BufSpec2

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

/-! ### `_bufferedreader_read_all` (bufferedio.c:1689-1777) -/

/-- One step of the `raw.read()` loop with an attached raw that has no hooks. -/
def readAllStep (fuel : Nat) (cur : Int) (acc : List Nat) (R : CH) (s : BufS) : BufS × Py Val :=
  let r := (s.raw.enter .read).1.raStep
  let s1 : BufS := { s with raw := r.1 }
  match r.2 with
  | .error e => (s1, .error e)
  | .ok (.obj .none) => (s1, .ok (if cur = 0 then .none else .bytes acc))
  | .ok (.obj (.bytes [])) => (s1, .ok (if cur = 0 then .bytes [] else .bytes acc))
  | .ok (.obj (.bytes b)) =>
    BC2.readAllLoop fuel (cur + b.length) (acc ++ b) R
      (if s1.absPos ≠ -1 then { s1 with absPos := s1.absPos + b.length } else s1)
  | .ok _ => (s1, .error (.typeError "read() should return bytes"))

theorem readAllLoop_step (fuel : Nat) (cur : Int) (acc : List Nat) (R : CH) (s : BufS)
    (hd : s.rawNull = false) (hh : s.raw.hooks = []) :
    BC2.readAllLoop (fuel + 1) cur acc R s = readAllStep fuel cur acc R s := by
  unfold BC2.readAllLoop readAllStep
  rw [BC2.bind_def, BC2.onRaw_nohook _ _ R s hd hh]
  dsimp only
  rcases ((s.raw.enter .read).1.raStep) with ⟨r, e | a⟩
  · rfl
  · rcases a with ((_ | _ | _ | (_ | ⟨b0, b⟩) | _)) | ⟨_, _, _⟩ | _
    all_goals (simp only [BC2.bind_def, BC2.ofPy, BC2.mod, BC2.pure_apply, BC2.thr])
    all_goals (try (by_cases hc : cur = 0 <;> simp [hc, BC2.pure_apply]))

/-- What `readAll` does after the read buffer is dropped, with `cur` the buffered count and
`data` its bytes. -/
def readAllTail (cur : Int) (data : List Nat) (R : CH) (s4 : BufS) : BufS × Py Val :=
  if s4.rawNull then ({ s4 with crashed := true }, .error crashErr) else
  match s4.raw.ra with
  | .inherit =>
    match BC2.rawReadall (BC2.fuelOf s4) [] false R s4 with
    | (s5, .error e) => (s5, .error e)
    | (s5, .ok tmp) => (s5, .ok (if cur = 0 then tmp else .bytes (data ++ tmp.bytesOf)))
  | .custom _ =>
    match BC2.onRawObj .readall Raw.raStep R s4 with
    | (s5, .error e) => (s5, .error e)
    | (s5, .ok (.error e)) => (s5, .error e)
    | (s5, .ok (.ok (.obj .none))) => (s5, .ok (if cur = 0 then .none else .bytes data))
    | (s5, .ok (.ok (.obj (.bytes b)))) => (s5, .ok (if cur = 0 then .bytes b else .bytes (data ++ b)))
    | (s5, .ok (.ok _)) => (s5, .error (.typeError "readall() should return bytes"))
  | .absent _ => BC2.readAllLoop (BC2.fuelOf s4 + s4.raw.ra.len) cur data R s4
  | .raises c m mro =>
    match BC2.onRawObj .readallGet (fun r => ({ r with excMro := mro }, PyExc.named c m)) R s4 with
    | (s5, .error e) => (s5, .error e)
    | (s5, .ok e) =>
      if mro.contains "AttributeError" then BC2.readAllLoop (BC2.fuelOf s4) cur data R s5
      else (s5, .error e)

theorem readAll_eq (R : CH) (s : BufS) :
    BC2.readAll R s =
      match BC2.prefixBytes s.pos (BC2.readahead s) R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok data) =>
        let s2 : BufS := { s1 with pos := s1.pos + BC2.readahead s }
        match (if s.writable then BC2.flushRewind R s2 else (s2, .ok ())) with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok ()) => readAllTail (BC2.readahead s) data R { s3 with readEnd := -1 } := by
  unfold BC2.readAll
  rw [BC2.bind_def, BC2.get_apply]
  dsimp only
  rw [BC2.bind_def]
  rcases BC2.prefixBytes s.pos (BC2.readahead s) R s with ⟨s1, e | data⟩
  · rfl
  · dsimp only
    simp only [BC2.bind_def, BC2.mod]
    by_cases hw : s.writable = true
    · simp only [hw, ite_true]
      rw [BC2.bind_def]
      rcases BC2.flushRewind R { s1 with pos := s1.pos + BC2.readahead s } with ⟨s3, e | u⟩
      · rfl
      · dsimp only
        simp only [BC2.resetRead, BC2.mod, BC2.get_apply, readAllTail, BC2.bind_def]
        by_cases hn : s3.rawNull = true
        · simp [hn, BC2.crash, BC2.mod, BC2.thr, BC2.bind_def]
        · simp only [hn, Bool.false_eq_true, ite_false, BC2.pure_apply]
          rcases hra : s3.raw.ra with _ | l | l | ⟨c, m, mro⟩
          · simp only [BC2.bind_def]
            rcases BC2.rawReadall _ [] false R _ with ⟨s5, e | tmp⟩
            · rfl
            · by_cases hc : BC2.readahead s = 0 <;> simp [hc, BC2.pure_apply]
          · simp only [BC2.bind_def]
            rcases BC2.onRawObj RCall.readall Raw.raStep R _ with ⟨s5, e | (e | a)⟩
            · rfl
            · rfl
            · rcases a with ((_ | _ | _ | _ | _)) | ⟨_, _, _⟩ | _ <;>
                by_cases hc : BC2.readahead s = 0 <;> simp [hc, BC2.pure_apply, BC2.ofPy, BC2.thr, BC2.bind_def, Val.bytesOf]
          · rfl
          · simp only [BC2.bind_def]
            rcases BC2.onRawObj RCall.readallGet _ R _ with ⟨s5, e | e⟩
            · rfl
            · by_cases ha : "AttributeError" ∈ mro <;> simp [ha, BC2.thr]
    · simp only [hw, Bool.false_eq_true, ite_false]
      show (do
          BC2.resetRead
          let s ← BC2.get
          if s.rawNull then BC2.crash
          match s.raw.ra with
          | .inherit =>
            let tmp ← BC2.rawReadall (BC2.fuelOf s) [] false
            if BC2.readahead _ = 0 then pure tmp
            else pure (.bytes (data ++ tmp.bytesOf))
          | .custom _ =>
            let r ← BC2.onRawObj .readall Raw.raStep
            let a ← BC2.ofPy r
            let tmp : Val ← match a with
              | .obj .none => pure .none
              | .obj (.bytes b) => pure (.bytes b)
              | _ => BC2.thr (.typeError "readall() should return bytes")
            if BC2.readahead _ = 0 then pure tmp
            else pure (.bytes (data ++ tmp.bytesOf))
          | .absent _ => BC2.readAllLoop (BC2.fuelOf s + s.raw.ra.len) (BC2.readahead _) data
          | .raises c m mro => do
            let e ← BC2.onRawObj .readallGet (fun r => ({ r with excMro := mro }, PyExc.named c m))
            if mro.contains "AttributeError" then BC2.readAllLoop (BC2.fuelOf s) (BC2.readahead _) data
            else BC2.thr e : BM Val) R { s1 with pos := s1.pos + BC2.readahead s } = _
      simp only [BC2.resetRead, BC2.mod, BC2.get_apply, readAllTail, BC2.bind_def]
      by_cases hn : s1.rawNull = true
      · simp [hn, BC2.crash, BC2.mod, BC2.thr, BC2.bind_def]
      · simp only [hn, Bool.false_eq_true, ite_false, BC2.pure_apply]
        rcases hra : s1.raw.ra with _ | l | l | ⟨c, m, mro⟩
        · simp only [BC2.bind_def]
          rcases BC2.rawReadall _ [] false R _ with ⟨s5, e | tmp⟩
          · rfl
          · by_cases hc : BC2.readahead s = 0 <;> simp [hc, BC2.pure_apply]
        · simp only [BC2.bind_def]
          rcases BC2.onRawObj RCall.readall Raw.raStep R _ with ⟨s5, e | (e | a)⟩
          · rfl
          · rfl
          · rcases a with ((_ | _ | _ | _ | _)) | ⟨_, _, _⟩ | _ <;>
              by_cases hc : BC2.readahead s = 0 <;> simp [hc, BC2.pure_apply, BC2.ofPy, BC2.thr, BC2.bind_def, Val.bytesOf]
        · rfl
        · simp only [BC2.bind_def]
          rcases BC2.onRawObj RCall.readallGet _ R _ with ⟨s5, e | e⟩
          · rfl
          · by_cases ha : "AttributeError" ∈ mro <;> simp [ha, BC2.thr]

/-- What the `raw.read()` loop of `_bufferedreader_read_all` returns, by the raw's script
`l` (`RAll.absent l`), from `current_size = cur` and chunks `acc`. -/
def cAbsentOut : Int → List Nat → List AStep → Py Val
  | cur, acc, [] => .ok (if cur = 0 then .bytes [] else .bytes acc)
  | cur, acc, a :: t => match a with
    | .raise c m _ => .error (.named c m)
    | .obj .none => .ok (if cur = 0 then .none else .bytes acc)
    | .obj (.bytes []) => .ok (if cur = 0 then .bytes [] else .bytes acc)
    | .obj (.bytes b) => cAbsentOut (cur + b.length) (acc ++ b) t
    | _ => .error (.typeError "read() should return bytes")

/-- How many bytes that loop adds to `abs_pos`: the non-empty answers before it stops. -/
def cAbsentAdded : List AStep → Nat
  | [] => 0
  | .obj (.bytes (x :: b)) :: t => (x :: b).length + cAbsentAdded t
  | _ => 0

theorem readAllLoop_closed (l : List AStep) : ∀ (fuel : Nat) (cur : Int) (acc : List Nat) (R : CH) (s : BufS),
    s.rawNull = false → s.raw.hooks = [] → s.raw.ra = .absent l → l.length < fuel → -1 ≤ s.absPos →
    (BC2.readAllLoop fuel cur acc R s).2 = cAbsentOut cur acc l ∧
    (BC2.readAllLoop fuel cur acc R s).1.absPos =
      (if s.absPos = -1 then -1 else s.absPos + cAbsentAdded l) := by
  induction l with
  | nil =>
    intro fuel cur acc R s hd hh hra hf hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [readAllLoop_step _ _ _ R s hd hh]
    simp only [readAllStep, Raw.raStep, Raw.enter, hra, cAbsentOut, cAbsentAdded]
    by_cases ha : s.absPos = -1 <;> simp [ha]
  | cons a t ih =>
    intro fuel cur acc R s hd hh hra hf hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [readAllLoop_step _ _ _ R s hd hh]
    simp only [readAllStep, Raw.raStep, Raw.enter, hra]
    rcases a with ((_ | _ | _ | (_ | ⟨x, b⟩) | _)) | ⟨c, m, mro⟩ | _
    all_goals try (simp only [Raw.astep, cAbsentOut, cAbsentAdded]; by_cases ha : s.absPos = -1 <;> simp [ha]; done)
    simp only [Raw.astep]
    have hf' : t.length < f := by simp at hf; omega
    by_cases ha : s.absPos = -1
    · have := ih f (cur + (x :: b).length) (acc ++ x :: b) R
        { s with raw := { s.raw with tick := s.raw.tick + 1, log := s.raw.log ++ [RCall.read], ra := .absent t } }
        hd hh rfl hf' (by simp; omega)
      simp only [ha, ne_eq, not_true_eq_false, ite_false, if_true] at this ⊢
      simpa [cAbsentOut, cAbsentAdded] using this
    · have := ih f (cur + (x :: b).length) (acc ++ x :: b) R
        { s with raw := { s.raw with tick := s.raw.tick + 1, log := s.raw.log ++ [RCall.read], ra := .absent t },
                 absPos := s.absPos + (x :: b).length }
        hd hh rfl hf' (by simp; omega)
      simp only [ha, ne_eq, not_false_eq_true, ite_true, if_false] at this ⊢
      constructor
      · simpa [cAbsentOut] using this.1
      · rw [this.2]; split <;> simp [cAbsentAdded] <;> omega


/-- `b"".join(chunks) or nodata` (_pyio.py:1107) as a value. -/
def pJoin (chunks : List Atom) (nodata : Option (List Nat)) : Py (Option (List Nat)) :=
  match chunks.findIdx? (fun a => match a with | .str _ => true | _ => false) with
  | some i => .error (.typeError s!"sequence item {i}: expected a bytes-like object, str found")
  | none =>
    let b := chunks.flatMap (fun a => match a with | .bytes b => b | _ => [])
    .ok (if b = [] then nodata else some b)

/-- What `_pyio`'s `self.raw.read()` loop (:1097-1107) returns, by the raw's script. -/
def pAbsentOut : List Atom → List AStep → Py (Option (List Nat))
  | ch, [] => pJoin ch (some [])
  | ch, a :: t => match a with
    | .raise c m _ => .error (.named c m)
    | .obj .none => pJoin ch none
    | .obj (.bytes []) => pJoin ch (some [])
    | .obj (.bytes b) => pAbsentOut (ch ++ [.bytes b]) t
    | .obj (.str c) => pAbsentOut (ch ++ [.str c]) t
    | .obj x => .error (.typeError s!"object of type '{BP2.atomName x}' has no len()")
    | .reprSelf => .error (.typeError "object of type 'SelfRepr' has no len()")

theorem joinChunks_eq (ch : List Atom) (nd : Option (List Nat)) (R : PH) (p : BufP) :
    BP2.joinChunks ch nd R p = (p, pJoin ch nd) := by
  unfold BP2.joinChunks pJoin
  rcases h : List.findIdx? _ ch with _ | i <;> simp only [h] <;> rfl

theorem pReadAllLoop_closed (l : List AStep) : ∀ (fuel : Nat) (ch : List Atom) (R : PH) (p : BufP),
    p.detached = false → p.raw.hooks = [] → p.raw.ra = .absent l → l.length < fuel →
    (BP2.readAllLoop fuel ch R p).2 = pAbsentOut ch l := by
  induction l with
  | nil =>
    intro fuel ch R p hd hh hra hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold BP2.readAllLoop
    rw [BP2.bind_def, BP2.onRaw_nohook _ _ _ R p hd hh]
    simp [Raw.raStep, Raw.enter, hra, BP2.bind_def, BP2.ofPy, joinChunks_eq, pAbsentOut]
  | cons a t ih =>
    intro fuel ch R p hd hh hra hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hf' : t.length < f := by simp at hf; omega
    unfold BP2.readAllLoop
    rw [BP2.bind_def, BP2.onRaw_nohook _ _ _ R p hd hh]
    simp only [Raw.raStep, Raw.enter, hra]
    rcases a with ((_ | _ | _ | (_ | ⟨x, b⟩) | c)) | ⟨c, m, mro⟩ | _
    all_goals try (simp [Raw.astep, BP2.bind_def, BP2.ofPy, joinChunks_eq, pAbsentOut, BP2.thr]; done)
    · simp only [Raw.astep, BP2.bind_def, BP2.ofPy, pAbsentOut]
      exact ih f _ R _ hd hh rfl hf'
    · simp only [Raw.astep, BP2.bind_def, BP2.ofPy, pAbsentOut]
      exact ih f _ R _ hd hh rfl hf'


/-- What the C `readall()` path returns from `current_size = cur`, buffered bytes `data` and
the raw's answer `a` (`b''` once its script is spent). -/
def cCustomOut (cur : Int) (data : List Nat) : AStep → Py Val
  | .raise c m _ => .error (.named c m)
  | .obj .none => .ok (if cur = 0 then .none else .bytes data)
  | .obj (.bytes b) => .ok (if cur = 0 then .bytes b else .bytes (data ++ b))
  | _ => .error (.typeError "readall() should return bytes")

/-- What `_pyio`'s `self.raw.readall()` path (:1092-1096) returns from the unread bytes `t`. -/
def pCustomOut (t : List Nat) : AStep → Py (Option (List Nat))
  | .raise c m _ => .error (.named c m)
  | .obj .none => .ok (if t ≠ [] then some t else none)
  | .obj (.bytes b) => .ok (some (t ++ b))
  | .obj x => .error (.typeError s!"can't concat {BP2.atomName x} to bytes")
  | .reprSelf => .error (.typeError "can't concat SelfRepr to bytes")

/-- The raw's next `readall`/`read` answer. -/
def raHead : List AStep → AStep
  | a :: _ => a
  | [] => .obj (.bytes [])

theorem readAllTail_custom (cur : Int) (data : List Nat) (R : CH) (s : BufS) (l : List AStep)
    (hd : s.rawNull = false) (hh : s.raw.hooks = []) (hra : s.raw.ra = .custom l) :
    (readAllTail cur data R s).2 = cCustomOut cur data (raHead l) := by
  unfold readAllTail
  simp only [hd, Bool.false_eq_true, ite_false, hra]
  unfold BC2.onRawObj
  rw [BC2.bind_of_ok (BC2.callback_nohook _ R s hh)]
  cases l with
  | nil => simp [BC2.bind_def, BC2.get_apply, BC2.put_apply, BC2.pure_apply, Raw.raStep, Raw.enter, hra, raHead, cCustomOut]
  | cons a t =>
    rcases a with ((_ | _ | _ | _ | _)) | ⟨c, m, mro⟩ | _ <;>
      simp [BC2.bind_def, BC2.get_apply, BC2.put_apply, BC2.pure_apply, Raw.raStep, Raw.enter, hra, raHead,
        cCustomOut, Raw.astep]

theorem readAllTail_absent (cur : Int) (data : List Nat) (R : CH) (s : BufS) (l : List AStep)
    (hd : s.rawNull = false) (hh : s.raw.hooks = []) (hra : s.raw.ra = .absent l) (hp : -1 ≤ s.absPos) :
    (readAllTail cur data R s).2 = cAbsentOut cur data l := by
  unfold readAllTail
  simp only [hd, Bool.false_eq_true, ite_false, hra]
  exact (readAllLoop_closed l _ cur data R s hd hh hra (by simp [RAll.len, BC2.fuelOf]) hp).1

/-- A callback on the raw object with no hooks: logged and counted, then the method's answer. -/
theorem onRawObj_nohook {α : Type} (c : RCall) (f : Raw → Raw × α) (R : CH) (s : BufS)
    (hh : s.raw.hooks = []) :
    BC2.onRawObj c f R s = ({ s with raw := (f (s.raw.enter c).1).1 }, .ok (f (s.raw.enter c).1).2) := by
  unfold BC2.onRawObj
  rw [BC2.bind_of_ok (BC2.callback_nohook _ R s hh)]
  simp [BC2.bind_def, BC2.get_apply, BC2.put_apply, BC2.pure_apply]

/-- A `readall` getter that raises (`PyObject_GetOptionalAttr`, :1713-1715), on an attached raw
with no re-entering hooks: the getter runs once (logged); an exception that is not an
`AttributeError` propagates with no other call; an `AttributeError` means no `readall`, so
`raw.read()` is called (logged) and answers `b''`: the result is `b''` with nothing buffered,
else the buffered bytes. -/
theorem readAllTail_raises (cur : Int) (data : List Nat) (R : CH) (s : BufS) (c m : String)
    (mro : List String) (hd : s.rawNull = false) (hh : s.raw.hooks = []) (hra : s.raw.ra = .raises c m mro) :
    (readAllTail cur data R s).2 =
      (if mro.contains "AttributeError" then .ok (if cur = 0 then .bytes [] else .bytes data)
       else .error (.named c m)) ∧
    (readAllTail cur data R s).1.raw.log =
      s.raw.log ++ (if mro.contains "AttributeError" then [.readallGet, .read] else [.readallGet]) := by
  unfold readAllTail
  simp only [hd, Bool.false_eq_true, ite_false, hra]
  rw [onRawObj_nohook _ _ R s hh]
  dsimp only
  by_cases ha : "AttributeError" ∈ mro
  · have hc : mro.contains "AttributeError" = true := by simpa using ha
    simp only [hc, ite_true]
    obtain ⟨f, hf⟩ : ∃ f, BC2.fuelOf s = f + 1 := ⟨BC2.fuelOf s - 1, by unfold BC2.fuelOf; omega⟩
    rw [hf, readAllLoop_step _ _ _ R _ (by simpa using hd) (by simp [Raw.enter, hh])]
    simp only [readAllStep, Raw.raStep, Raw.enter, hra]
    by_cases hc : cur = 0 <;> simp [hc]
  · have hc : mro.contains "AttributeError" = false := by simpa using ha
    simp [hc, ha, Raw.enter]

theorem pReadAll_custom (R : PH) (p : BufP) (l : List AStep)
    (hd : p.detached = false) (hh : p.raw.hooks = []) (hra : p.raw.ra = .custom l) :
    (BP2.readUnlocked (-1) R p).2 = pCustomOut (BP2.tail p) (raHead l) := by
  rw [readUnlockedSpec_proven (-1) R p (by omega)]
  simp only [ite_true, hd, Bool.false_eq_true, ite_false, hra]
  rw [BP2.onRaw_nohook _ _ _ R { p with readBuf := [], readPos := 0, detached := false } rfl hh]
  cases l with
  | nil => simp [Raw.raStep, Raw.enter, hra, raHead, pCustomOut]
  | cons a t =>
    rcases a with ((_ | _ | _ | _ | _)) | ⟨c, m, mro⟩ | _ <;>
      simp [Raw.raStep, Raw.enter, hra, raHead, pCustomOut, Raw.astep]

theorem pReadAll_absent (R : PH) (p : BufP) (l : List AStep)
    (hd : p.detached = false) (hh : p.raw.hooks = []) (hra : p.raw.ra = .absent l) :
    (BP2.readUnlocked (-1) R p).2 = pAbsentOut [.bytes (BP2.tail p)] l := by
  rw [readUnlockedSpec_proven (-1) R p (by omega)]
  simp only [ite_true, hd, Bool.false_eq_true, ite_false, hra]
  exact pReadAllLoop_closed l _ _ R { p with readBuf := [], readPos := 0, detached := false } rfl hh hra (by simp [RAll.len, BP2.fuelOf])

/-- C's read-all result as `_pyio`'s (`None` or bytes). -/
def toOpt : Py Val → Py (Option (List Nat))
  | .ok .none => .ok none
  | .ok (.bytes b) => .ok (some b)
  | .ok _ => .ok none
  | .error e => .error e

/-- An answer both read-all paths accept as `bytes`/`None`, or an exception. -/
def raOk : AStep → Bool
  | .obj .none | .obj (.bytes _) | .raise _ _ _ => true
  | _ => false

def flat (ch : List Atom) : List Nat := ch.flatMap (fun a => match a with | .bytes b => b | _ => [])

theorem absent_twin (l : List AStep) : ∀ ch : List Atom, (∀ a ∈ ch, ∃ b, a = .bytes b) → l.all raOk →
    toOpt (cAbsentOut (flat ch).length (flat ch) l) = pAbsentOut ch l := by
  have hj : ∀ ch : List Atom, (∀ a ∈ ch, ∃ b, a = .bytes b) → ∀ nd,
      pJoin ch nd = .ok (if flat ch = [] then nd else some (flat ch)) := by
    intro ch hch nd
    unfold pJoin
    rw [show List.findIdx? (fun a => match a with | .str _ => true | _ => false) ch = none by
      rw [List.findIdx?_eq_none_iff]
      intro a ha
      obtain ⟨b, rfl⟩ := hch a ha
      rfl]
    rfl
  induction l with
  | nil =>
    intro ch hch _
    rw [cAbsentOut, pAbsentOut, hj ch hch]
    by_cases hf : flat ch = [] <;> simp [hf, toOpt]
  | cons a t ih =>
    intro ch hch hok
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hok1, hok2⟩ := hok
    rcases a with ((_ | _ | _ | (_ | ⟨x, b⟩) | _)) | ⟨c, m, mro⟩ | _ <;> simp [raOk] at hok1
    · rw [cAbsentOut, pAbsentOut, hj ch hch]
      by_cases hf : flat ch = [] <;> simp [hf, toOpt]
    · rw [cAbsentOut, pAbsentOut, hj ch hch]
      by_cases hf : flat ch = [] <;> simp [hf, toOpt]
    · simp only [cAbsentOut, pAbsentOut]
      have := ih (ch ++ [.bytes (x :: b)]) (by
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hch a ha
        · exact ⟨_, rfl⟩) hok2
      simpa [flat] using this
    · rfl


theorem custom_twin (t : List Nat) (a : AStep) (h : raOk a = true) :
    toOpt (cCustomOut t.length t a) = pCustomOut t a := by
  rcases a with ((_ | _ | _ | _ | _)) | ⟨c, m, mro⟩ | _ <;> simp [raOk] at h
  · by_cases ht : t = [] <;> simp [ht, cCustomOut, pCustomOut, toOpt]
  · by_cases ht : t = [] <;> simp [ht, cCustomOut, pCustomOut, toOpt]
  · rfl

/-- `_bufferedreader_read_all` (bufferedio.c:1689-1777), whole body, for every state:

* `readAll_eq`: the buffered bytes are copied (`prefixBytes`, :1696-1703, its failure
  propagates), `pos` advances past them, a writable object's `flushRewind` runs (:1705-1710,
  its failure propagates), the read buffer is dropped (:1711), and `readAllTail` follows:
  `self->raw == NULL` crashes (:1713), an inherited `readall` is `RawIOBase.readall`, a custom
  one is called once (:1716-1734), and with none the `raw.read()` loop runs (:1736-1769);
* the custom `readall` path, on an attached raw with no re-entering hooks: `cCustomOut`, by the
  answer: its exception; `None` gives `None` with nothing buffered (:1725-1726) or the buffered
  bytes (:1728-1731); bytes `b` give `b`, or the buffered bytes followed by `b` (:1729); any other
  object `TypeError('readall() should return bytes')` (:1721-1724);
* the loop, on an attached raw with no hooks and `-1 ≤ abs_pos` (the type invariant: `abs_pos`
  is -1 or a position `_buffered_raw_tell`/`_buffered_raw_seek` accepted as `>= 0`, :793-800,
  :826-833, and only grows, :1667-1668, :1767-1768, :2018-2019): `cAbsentOut` over the whole
  script (its exception; `None` or `b''` (also a spent script) ending it with that object when
  nothing was gathered, else the joined chunks; bytes appended; anything else
  `TypeError('read() should return bytes')`), and `abs_pos` grows by exactly the bytes appended
  (`cAbsentAdded`) unless it is -1. The addition is not wrapped, as at :1667-1668 elsewhere in
  this model;
* the lookup itself (`PyObject_GetOptionalAttr`, :1713-1715) as a fallible outcome, on an
  attached raw with no re-entering hooks: present (`custom`, `inherit`), absent (`absent`), or
  a getter that raises (`raises`): its exception propagates with only the getter's call logged,
  unless it is an `AttributeError`, which counts as absent (`readAllTail_raises`). -/
def ReadAllCSpec : Prop :=
  (∀ (R : CH) (s : BufS),
    BC2.readAll R s =
      match BC2.prefixBytes s.pos (BC2.readahead s) R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok data) =>
        let s2 : BufS := { s1 with pos := s1.pos + BC2.readahead s }
        match (if s.writable then BC2.flushRewind R s2 else (s2, .ok ())) with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok ()) => readAllTail (BC2.readahead s) data R { s3 with readEnd := -1 }) ∧
  (∀ (cur : Int) (data : List Nat) (R : CH) (s : BufS) (l : List AStep),
    s.rawNull = false → s.raw.hooks = [] → s.raw.ra = .custom l →
    (readAllTail cur data R s).2 = cCustomOut cur data (raHead l)) ∧
  (∀ (fuel : Nat) (cur : Int) (acc : List Nat) (R : CH) (s : BufS) (l : List AStep),
    s.rawNull = false → s.raw.hooks = [] → s.raw.ra = .absent l → l.length < fuel → -1 ≤ s.absPos →
    (BC2.readAllLoop fuel cur acc R s).2 = cAbsentOut cur acc l ∧
    (BC2.readAllLoop fuel cur acc R s).1.absPos =
      (if s.absPos = -1 then -1 else s.absPos + cAbsentAdded l)) ∧
  (∀ (cur : Int) (data : List Nat) (R : CH) (s : BufS) (l : List AStep),
    s.rawNull = false → s.raw.hooks = [] → s.raw.ra = .absent l → -1 ≤ s.absPos →
    (readAllTail cur data R s).2 = cAbsentOut cur data l) ∧
  (∀ (cur : Int) (data : List Nat) (R : CH) (s : BufS) (c m : String) (mro : List String),
    s.rawNull = false → s.raw.hooks = [] → s.raw.ra = .raises c m mro →
    (readAllTail cur data R s).2 =
      (if mro.contains "AttributeError" then .ok (if cur = 0 then .bytes [] else .bytes data)
       else .error (.named c m)) ∧
    (readAllTail cur data R s).1.raw.log =
      s.raw.log ++ (if mro.contains "AttributeError" then [.readallGet, .read] else [.readallGet]))

theorem readAllCSpec_proven : ReadAllCSpec :=
  ⟨readAll_eq, fun cur data R s l hd hh hra => readAllTail_custom cur data R s l hd hh hra,
    fun fuel cur acc R s l hd hh hra hf hp => readAllLoop_closed l fuel cur acc R s hd hh hra hf hp,
    fun cur data R s l hd hh hra hp => readAllTail_absent cur data R s l hd hh hra hp,
    fun cur data R s c m mro hd hh hra => readAllTail_raises cur data R s c m mro hd hh hra⟩

/-- `read()` of everything, `io` against `_pyio`: a `BufferedReader` of buffer size 8 over the
bytes `d`, after `read(k)`, on a raw whose `readall`/`read()` answers the script given by `ra`. -/
def readAllRun (c : Bool) (d : List Nat) (k : Nat) (ra : RAll) : Py Val :=
  let ops := [BfOp.read (some k), .read none]
  let r : Raw := { plainRaw d with ra := ra }
  if c then lastResult (runC 0 r 8 ops) else lastResult (runP 0 r 8 ops)

/-- Twin agreement for every contents, read length and `readall`/`read()` script. -/
def ReadAllTwins : Prop := ∀ (d : List Nat) (k : Nat) (ra : RAll), readAllRun true d k ra = readAllRun false d k ra

/-- Refuted by a raw with no `readall` whose `read()` answers `'x'` and then `b'yz'`: C raises
`TypeError('read() should return bytes')` at the first answer; `_pyio` takes `len('x')`, calls
`read()` until `b''` (consuming `b'yz'`), and its `b"".join` raises `TypeError('sequence item 1: expected
a bytes-like object, str found')`. -/
theorem readAllTwins_refuted : ¬ReadAllTwins := by
  intro h
  exact absurd (h [] 0 (.absent [.obj (.str [120]), .obj (.bytes [121, 122])])) (by decide +kernel)

/-- The narrowed twin: once the C buffer's bytes `t` are copied out and `_pyio`'s unread bytes
are the same `t`, the two read-all paths give the same result (C's `None`/bytes as `_pyio`'s
`None`/bytes, the same exception) on any raw with its own `readall` or with none, attached with
no re-entering hooks, whose answers are bytes, `None` or exceptions; C also with `-1 ≤ abs_pos`
(the invariant of `ReadAllCSpec`). Non-bytes answers are where `readAllTwins_refuted` lies. -/
def ReadAllTwinsNarrow : Prop :=
  ∀ (t : List Nat) (R : CH) (s : BufS) (R' : PH) (p : BufP) (l : List AStep),
    s.rawNull = false → s.raw.hooks = [] → -1 ≤ s.absPos →
    p.detached = false → p.raw.hooks = [] → BP2.tail p = t → l.all raOk = true →
    ((s.raw.ra = .custom l ∧ p.raw.ra = .custom l) ∨ (s.raw.ra = .absent l ∧ p.raw.ra = .absent l)) →
    toOpt (readAllTail t.length t R s).2 = (BP2.readUnlocked (-1) R' p).2

theorem readAllTwinsNarrow_proven : ReadAllTwinsNarrow := by
  intro t R s R' p l hd hh hp hpd hph ht hok hra
  rcases hra with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [readAllTail_custom _ _ R s l hd hh h1, pReadAll_custom R' p l hpd hph h2, ht]
    apply custom_twin
    cases l with
    | nil => rfl
    | cons a _ => simp only [List.all_cons, Bool.and_eq_true] at hok; exact hok.1
  · rw [readAllTail_absent _ _ R s l hd hh h1 hp, pReadAll_absent R' p l hpd hph h2, ht]
    have := absent_twin l [.bytes t] (by simp) hok
    simpa [flat] using this

/-! ### `_buffered_readinto_generic` (bufferedio.c:1094-1174), `readinto`, `readinto1` -/

/-- What `readintoLoop` gathers: `written` only grows, by at most `remaining`, and the bytes of
the caller's buffer so far stay a prefix, extended by at most what `written` grew by (the raw's
count is checked against its length by `_bufferedreader_raw_read`, `RawReadChecks`). -/
theorem readintoLoop_bound (one : Bool) : ∀ (fuel : Nat) (rem w : Int) (out : List Nat) (R : CH) (s s' : BufS)
    (w' : Int) (o : List Nat), 0 ≤ rem → BC2.readintoLoop one fuel rem w out R s = (s', .ok (some (w', o))) →
    w ≤ w' ∧ w' ≤ w + rem ∧ out <+: o ∧ (o.length : Int) - out.length ≤ w' - w := by
  intro fuel
  induction fuel with
  | zero => intro rem w out R s s' w' o _ h; simp [BC2.readintoLoop, BC2.thr] at h
  | succ f ih =>
    intro rem w out R s s' w' o hr h
    unfold BC2.readintoLoop at h
    by_cases hp : rem > 0
    · simp only [hp, ite_true] at h
      obtain ⟨s1, s0, hg, h⟩ := BC2.bind_ok h
      simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      by_cases hz : rem > s.size
      · simp only [hz, ite_true] at h
        obtain ⟨s2, ⟨n, d⟩, hrr, h⟩ := BC2.bind_ok h
        have hb := rawReadChecks_proven.1 _ _ _ _ _ _ _ _ _ (by omega) hrr
        dsimp only at h
        by_cases h0 : n = 0 ∨ (n = -2 ∧ w > 0)
        · rw [if_pos h0] at h
          have := BC2.pure_ok h
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact ⟨Int.le_refl _, by omega, List.prefix_refl _, by omega⟩
        · rw [if_neg h0] at h
          by_cases h2 : n = -2
          · rw [if_pos h2] at h
            have := BC2.pure_ok h
            simp at this
          · rw [if_neg h2] at h
            have hn : 0 < n ∧ n ≤ rem ∧ (d.length : Int) ≤ n := by omega
            have hpl : ((BC2.pad n d 255).length : Int) = n := by
              simp [BC2.pad]; omega
            cases one
            · simp only [Bool.false_eq_true, ite_false] at h
              obtain ⟨h1, h2', hp1, hl1⟩ := ih (rem - n) _ _ R _ _ _ _ (by omega) h
              refine ⟨by omega, by omega, List.IsPrefix.trans (List.prefix_append _ _) hp1, ?_⟩
              simp only [List.length_append] at hl1 ⊢
              push_cast at hl1 ⊢
              omega
            · simp only [ite_true] at h
              have := BC2.pure_ok h
              simp only [Option.some.injEq, Prod.mk.injEq] at this
              obtain ⟨rfl, rfl⟩ := this
              refine ⟨by omega, by omega, List.prefix_append _ _, ?_⟩
              simp only [List.length_append]
              push_cast
              omega
      · simp only [hz, ite_false] at h
        by_cases hw : (!(one && decide (w ≠ 0))) = true
        · rw [if_pos hw] at h
          obtain ⟨s2, n, hfb, h⟩ := BC2.bind_ok h
          by_cases hn : n > 0
          · simp only [hn, ite_true] at h
            obtain ⟨s3, s3', hg3, h⟩ := BC2.bind_ok h
            simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hg3
            obtain ⟨rfl, rfl⟩ := hg3
            obtain ⟨s4, u, -, h⟩ := BC2.bind_ok h
            obtain ⟨s5, u', hm, h⟩ := BC2.bind_ok h
            simp only [BC2.mod, Prod.mk.injEq] at hm
            obtain ⟨rfl, -⟩ := hm
            obtain ⟨h1, h2', hp1, hl1⟩ := ih _ _ _ R _ _ _ _ (by omega) h
            refine ⟨by omega, by omega, List.IsPrefix.trans (List.prefix_append _ _) hp1, ?_⟩
            have hsl : ∀ (b : List Nat) (q : Nat), ((slice b q (min n rem).toNat).length : Int) ≤ min n rem := by
              intro b q
              simp only [slice, List.length_take]
              omega
            have := hsl s2.buffer s2.pos.toNat
            simp only [List.length_append] at hl1 ⊢
            push_cast at hl1 ⊢
            omega
          · simp only [hn, ite_false] at h
            split at h
            · have := BC2.pure_ok h; simp only [Option.some.injEq, Prod.mk.injEq] at this
              obtain ⟨rfl, rfl⟩ := this
              exact ⟨Int.le_refl _, by omega, List.prefix_refl _, by omega⟩
            · split at h
              · have := BC2.pure_ok h; simp at this
              · have := BC2.pure_ok h; simp only [Option.some.injEq, Prod.mk.injEq] at this
                obtain ⟨rfl, rfl⟩ := this
                exact ⟨Int.le_refl _, by omega, List.prefix_refl _, by omega⟩
        · rw [if_neg hw] at h
          have := BC2.pure_ok h; simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact ⟨Int.le_refl _, by omega, List.prefix_refl _, by omega⟩
    · simp only [hp, ite_false] at h
      have := BC2.pure_ok h; simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨Int.le_refl _, by omega, List.prefix_refl _, by omega⟩

/-- What `readinto1`'s loop does once data is written (`written != 0`): `readinto1 && written`
skips the fill (:1140, :1151-1152), so only `remaining > buffer_size` can still read, straight
into the caller's buffer, once (:1133-1136, :1164-1167). -/
def readinto1Tail (rem w : Int) (out : List Nat) : BM (Option (Int × List Nat)) := do
  if rem > 0 then
    let s ← BC2.get
    if rem > s.size then
      let (n, d) ← BC2.rawRead none none rem (BC2.fuelOf s)
      if n = 0 ∨ (n = -2 ∧ w > 0) then pure (some (w, out))
      else if n = -2 then pure none
      else pure (some (w + n, out ++ BC2.pad n d 255))
    else pure (some (w, out))
  else pure (some (w, out))

/-- `readinto1`'s loop with the recursion removed: one raw read straight into the caller's
buffer, or one `_bufferedreader_fill_buffer` whose bytes are copied out and then
`readinto1Tail`, which reads again only when `remaining - n > buffer_size`, that is when a
re-entrant `__init__` shrank `buffer_size` during the fill. -/
def readinto1Once (rem w : Int) (out : List Nat) : BM (Option (Int × List Nat)) := do
  if rem > 0 then
    let s ← BC2.get
    if rem > s.size then
      let (n, d) ← BC2.rawRead none none rem (BC2.fuelOf s)
      if n = 0 ∨ (n = -2 ∧ w > 0) then pure (some (w, out))
      else if n = -2 then pure none
      else pure (some (w + n, out ++ BC2.pad n d 255))
    else if w = 0 then
      let n ← BC2.fillBuffer
      if n > 0 then
        let s ← BC2.get
        let k := min n rem
        BC2.bufCopy s.pos k
        BC2.mod fun s => { s with pos := s.pos + k }
        readinto1Tail (rem - k) (w + k) (out ++ slice s.buffer s.pos.toNat k.toNat)
      else if n = 0 ∨ (n = -2 ∧ w > 0) then pure (some (w, out))
      else if n = -2 then pure none
      else pure (some (w, out))
    else pure (some (w, out))
  else pure (some (w, out))

theorem readinto1_tail (fuel : Nat) (rem w : Int) (out : List Nat) (hw : w ≠ 0) :
    BC2.readintoLoop true (fuel + 1) rem w out = readinto1Tail rem w out := by
  funext R s
  unfold readinto1Tail
  rw [BC2.readintoLoop]
  by_cases hp : rem > 0
  · simp only [hp, ite_true, BC2.bind_def, BC2.get_apply]
    by_cases hz : rem > s.size
    · simp only [hz, ite_true]
    · simp [hz, hw, BC2.pure_apply]
  · simp [hp, BC2.pure_apply]

theorem readinto1_once (fuel : Nat) (rem w : Int) (out : List Nat) (hw : 0 ≤ w) :
    BC2.readintoLoop true (fuel + 2) rem w out = readinto1Once rem w out := by
  funext R s
  unfold readinto1Once
  rw [BC2.readintoLoop]
  by_cases hp : rem > 0
  · simp only [hp, ite_true, BC2.bind_def, BC2.get_apply]
    by_cases hz : rem > s.size
    · simp only [hz, ite_true]
    · simp only [hz, ite_false, Bool.true_and]
      by_cases h0 : w = 0
      · subst h0
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_false, ite_true]
        refine congrArg (fun f => (BC2.fillBuffer >>= f) R s) (funext fun n => ?_)
        by_cases hn : n > 0
        · simp only [hn, ite_true]
          have hk : (0 : Int) + min n rem ≠ 0 := by omega
          simp only [readinto1_tail fuel _ (0 + min n rem) _ hk]
        · simp only [hn, ite_false]
      · simp [h0, BC2.pure_apply]
  · simp [hp, BC2.pure_apply]


/-- `readinto`'s loop (`readinto1 = 0`), one pass, every outcome written out: `remaining <= 0`
ends it with `written` (:1129); `remaining > buffer_size` reads straight into the caller's
buffer at `written` (:1133-1136), and then `0` (EOF) ends it with `written`, `-2` (would block)
ends it with `written` when data was written and with `None` when none was (:1154-1161), an
exception propagates, and a count `n > 0` goes round again with `written + n`,
`remaining - n` and the bytes appended (:1130); otherwise `_bufferedreader_fill_buffer`
(:1141): its exception propagates, `n > 0` copies `min(n, remaining)` bytes from `pos`
(`bufCopy`, :1143-1146), advances `pos` and goes round again (:1147-1148, :1130), `-2` is
`written` or `None` as above, and `0` ends it with `written`. -/
theorem readinto0_step (fuel : Nat) (rem w : Int) (out : List Nat) (R : CH) (s : BufS) :
    BC2.readintoLoop false (fuel + 1) rem w out R s =
      if rem ≤ 0 then (s, .ok (some (w, out)))
      else if rem > s.size then
        match BC2.rawRead none none rem (BC2.fuelOf s) R s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok (n, d)) =>
          if n = 0 then (s1, .ok (some (w, out)))
          else if n = -2 then (s1, .ok (if w > 0 then some (w, out) else none))
          else BC2.readintoLoop false fuel (rem - n) (w + n) (out ++ BC2.pad n d 255) R s1
      else
        match BC2.fillBuffer R s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok n) =>
          if n > 0 then
            match BC2.bufCopy s1.pos (min n rem) R s1 with
            | (s2, .error e) => (s2, .error e)
            | (s2, .ok ()) =>
              BC2.readintoLoop false fuel (rem - min n rem) (w + min n rem)
                (out ++ slice s1.buffer s1.pos.toNat (min n rem).toNat) R { s2 with pos := s2.pos + min n rem }
          else if n = -2 then (s1, .ok (if w > 0 then some (w, out) else none))
          else (s1, .ok (some (w, out))) := by
  rw [BC2.readintoLoop]
  by_cases hp : rem > 0
  · have hp' : ¬ rem ≤ 0 := by omega
    simp only [hp, hp', ite_true, ite_false, BC2.bind_def, BC2.get_apply]
    by_cases hz : rem > s.size
    · simp only [hz, ite_true]
      rw [BC2.bind_def]
      rcases BC2.rawRead none none rem (BC2.fuelOf s) R s with ⟨s1, e | ⟨n, d⟩⟩
      · rfl
      · dsimp only
        by_cases h0 : n = 0
        · simp [h0, BC2.pure_apply]
        · by_cases h2 : n = -2
          · by_cases hw : w > 0 <;> simp [h0, h2, hw, BC2.pure_apply]
          · simp [h0, h2]
    · simp only [hz, ite_false, Bool.false_and, Bool.not_false, ite_true]
      rw [BC2.bind_def]
      rcases BC2.fillBuffer R s with ⟨s1, e | n⟩
      · rfl
      · dsimp only
        by_cases hn : n > 0
        · simp only [hn, ite_true, BC2.bind_def, BC2.get_apply]
          rcases BC2.bufCopy s1.pos (min n rem) R s1 with ⟨s2, e | u⟩
          · rfl
          · rfl
        · simp only [hn, ite_false]
          by_cases h0 : n = 0
          · simp [h0, BC2.pure_apply]
          · by_cases h2 : n = -2
            · by_cases hw : w > 0 <;> simp [h0, h2, hw, BC2.pure_apply]
            · simp [h0, h2, BC2.pure_apply]
  · have hp' : rem ≤ 0 := by omega
    simp [hp, hp', BC2.pure_apply]

/-- The loop answers `None` only when nothing was written before it (`written <= 0` on
entry): `written` never shrinks, and `-2` gives `None` only with `written == 0` (:1154-1161).
So `readinto`/`readinto1` return `None` only when no byte came from the buffer either. -/
theorem readintoLoop_none (one : Bool) : ∀ (fuel : Nat) (rem w : Int) (out : List Nat) (R : CH) (s s' : BufS),
    BC2.readintoLoop one fuel rem w out R s = (s', .ok none) → w ≤ 0 := by
  intro fuel
  induction fuel with
  | zero => intro rem w out R s s' h; simp [BC2.readintoLoop, BC2.thr] at h
  | succ f ih =>
    intro rem w out R s s' h
    unfold BC2.readintoLoop at h
    by_cases hp : rem > 0
    · simp only [hp, ite_true] at h
      obtain ⟨s1, s0, hg, h⟩ := BC2.bind_ok h
      simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      by_cases hz : rem > s.size
      · simp only [hz, ite_true] at h
        obtain ⟨s2, ⟨n, d⟩, hrr, h⟩ := BC2.bind_ok h
        have hb := rawReadChecks_proven.1 _ _ _ _ _ _ _ _ _ (by omega) hrr
        dsimp only at h
        by_cases h0 : n = 0 ∨ (n = -2 ∧ w > 0)
        · rw [if_pos h0] at h; have := BC2.pure_ok h; simp at this
        · rw [if_neg h0] at h
          by_cases h2 : n = -2
          · omega
          · rw [if_neg h2] at h
            cases one
            · simp only [Bool.false_eq_true, ite_false] at h
              have := ih _ _ _ R _ _ h
              omega
            · simp only [ite_true] at h
              have := BC2.pure_ok h; simp at this
      · simp only [hz, ite_false] at h
        by_cases hw : (!(one && decide (w ≠ 0))) = true
        · rw [if_pos hw] at h
          obtain ⟨s2, n, hfb, h⟩ := BC2.bind_ok h
          by_cases hn : n > 0
          · simp only [hn, ite_true] at h
            obtain ⟨s3, s3', hg3, h⟩ := BC2.bind_ok h
            obtain ⟨s4, u, -, h⟩ := BC2.bind_ok h
            obtain ⟨s5, u', -, h⟩ := BC2.bind_ok h
            have := ih _ _ _ R _ _ h
            omega
          · simp only [hn, ite_false] at h
            by_cases h0 : n = 0 ∨ (n = -2 ∧ w > 0)
            · rw [if_pos h0] at h; have := BC2.pure_ok h; simp at this
            · rw [if_neg h0] at h
              by_cases h2 : n = -2
              · omega
              · rw [if_neg h2] at h; have := BC2.pure_ok h; simp at this
        · rw [if_neg hw] at h; have := BC2.pure_ok h; simp at this
    · simp only [hp, ite_false] at h; have := BC2.pure_ok h; simp at this

theorem readinto_init_err (len : Nat) (one : Bool) (R : CH) (s : BufS) (hk : s.ok = false) :
    BC2.readinto len one R s = (s, .error (BC2.initErr s)) := by
  unfold BC2.readinto
  rw [BC2.bind_def, BC2.checkInit_err R s hk]

theorem readinto_eq (len : Nat) (one : Bool) (R : CH) (s : BufS) (hk : s.ok = true) :
    BC2.readinto len one R s =
      match BC2.checkClosed "readinto of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        let n := BC2.readahead s1
        if n > 0 ∧ n ≥ len then
          match BC2.bufCopy s1.pos len R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => ({ s2 with pos := s2.pos + len },
              .ok (BC2.readintoFin len (slice s1.buffer s1.pos.toNat len) (.int len)))
        else
          match BC2.bufCopy s1.pos n R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) =>
            BC2.locked (BC2.readintoLocked len one (if n > 0 then n else 0)
                (if n > 0 then slice s1.buffer s1.pos.toNat n.toNat else []))
              R (if n > 0 then { s2 with pos := s2.pos + n } else s2) := by
  unfold BC2.readinto
  rw [BC2.bind_def, BC2.checkInit_ok R s hk]
  dsimp only
  rw [BC2.bind_def]
  rcases BC2.checkClosed "readinto of closed file" R s with ⟨s1, e | u⟩
  · rfl
  · dsimp only
    simp only [BC2.bind_def, BC2.get_apply]
    by_cases hf : BC2.readahead s1 > 0 ∧ BC2.readahead s1 ≥ len
    · simp only [hf, and_self, ite_true]
      rw [BC2.bind_def]
      rcases BC2.bufCopy s1.pos len R s1 with ⟨s2, e | u⟩
      · rfl
      · simp [BC2.mod, BC2.pure_apply, BC2.bind_def]
    · simp only [hf, ite_false]
      rw [BC2.bind_def]
      rcases BC2.bufCopy s1.pos (BC2.readahead s1) R s1 with ⟨s2, e | u⟩
      · rfl
      · dsimp only
        by_cases hn : BC2.readahead s1 > 0
        · simp [hn, BC2.mod, BC2.bind_def]
        · simp [hn, BC2.pure_apply, BC2.bind_def]

theorem readintoLocked_eq (len : Nat) (one : Bool) (w0 : Int) (out : List Nat) (R : CH) (s : BufS) :
    BC2.readintoLocked len one w0 out R s =
      match (if s.writable then BC2.flushRewind R s else (s, .ok ())) with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        let s2 : BufS := { s1 with readEnd := -1, pos := 0 }
        match BC2.readintoLoop one (BC2.fuelOf s2 + len) (len - w0) w0 out R s2 with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok (some (w, o))) => (s3, .ok (BC2.readintoFin len o (.int w)))
        | (s3, .ok none) => (s3, .ok (BC2.readintoFin len out .none)) := by
  unfold BC2.readintoLocked
  rw [BC2.bind_def, BC2.get_apply]
  dsimp only
  by_cases hw : s.writable = true
  · simp only [hw, ite_true, BC2.bind_def]
    rcases BC2.flushRewind R s with ⟨s1, e | u⟩
    · rfl
    · simp only [BC2.resetRead, BC2.mod, BC2.get_apply, BC2.bind_def]
      rcases BC2.readintoLoop _ _ _ _ _ R _ with ⟨s3, e | (_ | ⟨w, o⟩)⟩ <;> simp [BC2.pure_apply]
  · have hw' : s.writable = false := by simpa using hw
    have e1 : (if s.writable = true then BC2.flushRewind R s else (s, Except.ok ())) = (s, .ok ()) := by
      rw [if_neg hw]
    rw [e1, if_neg hw]
    dsimp only
    simp only [BC2.resetRead, BC2.mod, BC2.get_apply, BC2.bind_def]
    rcases BC2.readintoLoop _ _ _ _ _ R _ with ⟨s3, e | (_ | ⟨w, o⟩)⟩ <;> simp [BC2.pure_apply]

theorem stepOp_readintoObj (a : Atom) (one : Bool) (R : CH) (s : BufS) :
    BC2.stepOp (.readintoObj a one) R s =
      (s, .error (.typeError s!"{if one then "readinto1" else "readinto"}() argument must be read-write bytes-like object, not {BC2.badArgName a}")) := by
  simp [BC2.stepOp, BC2.bind_def, BC2.get_apply, BC2.readintoArgErr, BC2.thr]

theorem stepOp_readinto (n : Nat) (R : CH) (s : BufS) (hr : s.readable = true) :
    BC2.stepOp (.readinto n) R s = BC2.readinto n false R s ∧
    BC2.stepOp (.readinto1 n) R s = BC2.readinto n true R s := by
  constructor <;> simp [BC2.stepOp, BC2.bind_def, BC2.get_apply, hr]


/-- `_io__Buffered_readinto_impl` and `_io__Buffered_readinto1_impl` (bufferedio.c:1184-1188,
:1198-1202) with their clinic wrappers, and `_buffered_readinto_generic` (:1094-1174), whole
body, for every state, length, mode and re-entry handler:

1. the converter: an object that is not a writable buffer (`None`, an int, a bool, a str, a
   read-only `bytes`) raises `TypeError('<readinto|readinto1>() argument must be read-write
   bytes-like object, not <type>')` with no call and no change, before `CHECK_INITIALIZED`;
2. on a readable object `readinto(b)` is `_buffered_readinto_generic(.., 0)` and `readinto1(b)`
   is `(.., 1)` (the writer inherits `BufferedIOBase`'s, `pyio-bufferediobase-c-readinto`);
3. uninitialized or detached: the `CHECK_INITIALIZED` error, nothing else;
4. `CHECK_CLOSED`, then with `n = READAHEAD`: `n > 0` and `n >= len(b)` copies `len(b)` buffered
   bytes and returns `len(b)` with no lock and no call; otherwise the `n > 0` buffered bytes are
   copied and counted, `pos` advances, and the locked part follows;
5. the locked part: a writable object's flush and rewind (failure propagates), the read buffer
   dropped and `pos = 0`, the loop, and the count `written` (or `None`) with the buffer;
6. the loop's result: `written` grows by at most `remaining`, the bytes so far stay a prefix;
7. `readinto1`: one raw read or one fill, then `readinto1Tail`, which reads again only when a
   re-entrant `__init__` shrank `buffer_size` below what is left (`readinto1_tail`);
8. `readinto` (`readinto1 = 0`): each pass of the loop, every outcome (`readinto0_step`): the
   choice between a raw read straight into the caller's buffer (`remaining > buffer_size`) and a
   fill of the internal buffer copied out; `0` ends it with `written`, `-2` with `written` or,
   when nothing was written, `None`; an exception propagates; data goes round again;
9. `None` only when nothing was written before the loop (`readintoLoop_none`). -/
def ReadintoCSpec : Prop :=
  (∀ (a : Atom) (one : Bool) (R : CH) (s : BufS),
    BC2.stepOp (.readintoObj a one) R s =
      (s, .error (.typeError s!"{if one then "readinto1" else "readinto"}() argument must be read-write bytes-like object, not {BC2.badArgName a}"))) ∧
  (∀ (n : Nat) (R : CH) (s : BufS), s.readable = true →
    BC2.stepOp (.readinto n) R s = BC2.readinto n false R s ∧
    BC2.stepOp (.readinto1 n) R s = BC2.readinto n true R s) ∧
  (∀ (len : Nat) (one : Bool) (R : CH) (s : BufS), s.ok = false →
    BC2.readinto len one R s = (s, .error (BC2.initErr s))) ∧
  (∀ (len : Nat) (one : Bool) (R : CH) (s : BufS), s.ok = true →
    BC2.readinto len one R s =
      match BC2.checkClosed "readinto of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        let n := BC2.readahead s1
        if n > 0 ∧ n ≥ len then
          match BC2.bufCopy s1.pos len R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => ({ s2 with pos := s2.pos + len },
              .ok (BC2.readintoFin len (slice s1.buffer s1.pos.toNat len) (.int len)))
        else
          match BC2.bufCopy s1.pos n R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) =>
            BC2.locked (BC2.readintoLocked len one (if n > 0 then n else 0)
                (if n > 0 then slice s1.buffer s1.pos.toNat n.toNat else []))
              R (if n > 0 then { s2 with pos := s2.pos + n } else s2)) ∧
  (∀ (len : Nat) (one : Bool) (w0 : Int) (out : List Nat) (R : CH) (s : BufS),
    BC2.readintoLocked len one w0 out R s =
      match (if s.writable then BC2.flushRewind R s else (s, .ok ())) with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        let s2 : BufS := { s1 with readEnd := -1, pos := 0 }
        match BC2.readintoLoop one (BC2.fuelOf s2 + len) (len - w0) w0 out R s2 with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok (some (w, o))) => (s3, .ok (BC2.readintoFin len o (.int w)))
        | (s3, .ok none) => (s3, .ok (BC2.readintoFin len out .none))) ∧
  (∀ (one : Bool) (fuel : Nat) (rem w : Int) (out : List Nat) (R : CH) (s s' : BufS) (w' : Int)
    (o : List Nat), 0 ≤ rem → BC2.readintoLoop one fuel rem w out R s = (s', .ok (some (w', o))) →
    w ≤ w' ∧ w' ≤ w + rem ∧ out <+: o ∧ (o.length : Int) - out.length ≤ w' - w) ∧
  (∀ (fuel : Nat) (rem w : Int) (out : List Nat), 0 ≤ w →
    BC2.readintoLoop true (fuel + 2) rem w out = readinto1Once rem w out) ∧
  (∀ (fuel : Nat) (rem w : Int) (out : List Nat), w ≠ 0 →
    BC2.readintoLoop true (fuel + 1) rem w out = readinto1Tail rem w out) ∧
  (∀ (fuel : Nat) (rem w : Int) (out : List Nat) (R : CH) (s : BufS),
    BC2.readintoLoop false (fuel + 1) rem w out R s =
      if rem ≤ 0 then (s, .ok (some (w, out)))
      else if rem > s.size then
        match BC2.rawRead none none rem (BC2.fuelOf s) R s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok (n, d)) =>
          if n = 0 then (s1, .ok (some (w, out)))
          else if n = -2 then (s1, .ok (if w > 0 then some (w, out) else none))
          else BC2.readintoLoop false fuel (rem - n) (w + n) (out ++ BC2.pad n d 255) R s1
      else
        match BC2.fillBuffer R s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok n) =>
          if n > 0 then
            match BC2.bufCopy s1.pos (min n rem) R s1 with
            | (s2, .error e) => (s2, .error e)
            | (s2, .ok ()) =>
              BC2.readintoLoop false fuel (rem - min n rem) (w + min n rem)
                (out ++ slice s1.buffer s1.pos.toNat (min n rem).toNat) R { s2 with pos := s2.pos + min n rem }
          else if n = -2 then (s1, .ok (if w > 0 then some (w, out) else none))
          else (s1, .ok (some (w, out)))) ∧
  (∀ (one : Bool) (fuel : Nat) (rem w : Int) (out : List Nat) (R : CH) (s s' : BufS),
    BC2.readintoLoop one fuel rem w out R s = (s', .ok none) → w ≤ 0)

theorem readintoCSpec_proven : ReadintoCSpec :=
  ⟨stepOp_readintoObj, stepOp_readinto, readinto_init_err, readinto_eq, readintoLocked_eq,
    fun one => readintoLoop_bound one, readinto1_once, readinto1_tail, readinto0_step,
    fun one => readintoLoop_none one⟩

/-! ### `_buffered_readline` (bufferedio.c:1205-1311) and `_io__Buffered_readline_impl` -/

theorem findIdx_some (l : List Nat) (c : Nat) : ∀ i, findIdx? l c = some i →
    c ∉ l.take i ∧ i < l.length := by
  induction l with
  | nil => intro i h; simp [findIdx?] at h
  | cons x xs ih =>
    intro i h
    unfold findIdx? at h
    by_cases hx : x = c
    · simp only [hx, ite_true, Option.some.injEq] at h
      subst h; simp
    · simp only [hx, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih j hj
      refine ⟨?_, by simp; omega⟩
      simp only [List.take_succ_cons, List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, h1⟩

theorem findIdx_none (l : List Nat) (c : Nat) : findIdx? l c = none → c ∉ l := by
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    unfold findIdx? at h
    by_cases hx : x = c
    · simp [hx] at h
    · simp only [hx, ite_false, Option.map_eq_none_iff] at h
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, ih h⟩

/-- A found line: everything before its last byte is free of `\n`. -/
theorem take_line (l : List Nat) (i : Nat) (h : findIdx? l 10 = some i) (acc : List Nat) (ha : 10 ∉ acc) :
    10 ∉ (acc ++ l.take (i + 1)).dropLast := by
  obtain ⟨h1, h2⟩ := findIdx_some l 10 i h
  have : l.take (i + 1) = l.take i ++ [l[i]] := by
    rw [List.take_succ, List.getElem?_eq_getElem h2]; rfl
  rw [this, ← List.append_assoc, List.dropLast_concat]
  simp only [List.mem_append, not_or]
  exact ⟨ha, h1⟩

theorem locked_ok {α : Type} (m : BM α) (R : CH) (s s' : BufS) (a : α)
    (h : BC2.locked m R s = (s', .ok a)) : ∃ s1 s2, m R s1 = (s2, .ok a) := by
  unfold BC2.locked at h
  obtain ⟨s1, u, -, h⟩ := BC2.bind_ok h
  obtain ⟨s2, x, hx, h⟩ := BC2.bind_ok h
  simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨s3, r, hr, h⟩ := BC2.bind_ok h
  obtain ⟨s4, y, hy, h⟩ := BC2.bind_ok h
  simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hy
  obtain ⟨rfl, rfl⟩ := hy
  dsimp only at h
  split at h
  · obtain ⟨s5, z, h5, -⟩ := BC2.bind_ok h
    exact absurd h5 (BC2.crash_not_ok _ _ _ _)
  · obtain ⟨s6, w, -, h⟩ := BC2.bind_ok h
    simp only [BC2.ofPy, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨s1, (m R s1).1, ?_⟩
    unfold BC2.attempt at hr
    rcases hm : m R s1 with ⟨t, e | b⟩ <;> rw [hm] at hr <;> dsimp only at hr <;>
      by_cases hc : t.crashed = true <;> simp [hc] at hr
    simp [hr.2]


theorem mem_dropLast {l : List Nat} {a : Nat} (h : a ∈ l.dropLast) : a ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      simp only [List.dropLast_cons₂, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using ih h)

theorem slice_len (b : List Nat) (q : Nat) (n : Int) : ((slice b q n.toNat).length : Int) ≤ max n 0 := by
  simp only [slice, List.length_take]; omega

theorem readlineLoop_result : ∀ (fuel : Nat) (limit : Int) (acc : List Nat) (R : CH) (s s' : BufS) (r : List Nat),
    10 ∉ acc → BC2.readlineLoop fuel limit acc R s = (s', .ok r) →
    10 ∉ r.dropLast ∧ (0 ≤ limit → (r.length : Int) ≤ acc.length + limit) := by
  intro fuel
  induction fuel with
  | zero => intro limit acc R s s' r _ h; simp [BC2.readlineLoop, BC2.thr] at h
  | succ f ih =>
    intro limit acc R s s' r ha h
    unfold BC2.readlineLoop at h
    obtain ⟨s1, u, -, h⟩ := BC2.bind_ok h
    obtain ⟨s2, n, -, h⟩ := BC2.bind_ok h
    by_cases hn : n ≤ 0
    · simp only [hn, ite_true] at h
      have := BC2.pure_ok h; subst this
      refine ⟨fun hm => ha (mem_dropLast hm), fun _ => by omega⟩
    · simp only [hn, ite_false] at h
      obtain ⟨s3, u3, -, h⟩ := BC2.bind_ok h
      obtain ⟨s4, s4', hg, h⟩ := BC2.bind_ok h
      simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      generalize hm : (if limit ≥ 0 ∧ n > limit then limit else n) = m at h
      have hml : 0 ≤ limit → m ≤ limit := by intro hl; rw [← hm]; split <;> omega
      have hseg := slice_len s3.buffer 0 m
      try dsimp only at h
      rcases hf : findIdx? (slice s3.buffer 0 m.toNat) 10 with _ | i
      · simp only [hf] at h
        have hno := findIdx_none _ 10 hf
        have hm0 : 0 ≤ m := by rw [← hm]; split <;> omega
        split at h
        · obtain ⟨s5, u5, -, h⟩ := BC2.bind_ok h
          have := BC2.pure_ok h; subst this
          refine ⟨fun hmem => ?_, fun hl => ?_⟩
          · have := mem_dropLast hmem
            simp only [List.mem_append] at this
            rcases this with h1 | h1
            · exact ha h1
            · exact hno h1
          · simp only [List.length_append]; omega
        · have ha' : 10 ∉ acc ++ slice s3.buffer 0 m.toNat := by
            simp only [List.mem_append, not_or]; exact ⟨ha, hno⟩
          obtain ⟨h1, h2⟩ := ih _ _ R _ _ _ ha' h
          refine ⟨h1, fun hl => ?_⟩
          have := h2 (by split <;> omega)
          simp only [List.length_append] at this
          split at this <;> omega
      · simp only [hf] at h
        obtain ⟨s5, u5, -, h⟩ := BC2.bind_ok h
        have := BC2.pure_ok h; subst this
        refine ⟨take_line _ i hf acc ha, fun hl => ?_⟩
        have := findIdx_some _ 10 i hf
        simp only [List.length_append, List.length_take]
        have hm0 : 0 ≤ m := by rw [← hm]; split <;> omega
        omega

theorem readlineLocked_eq (n limit : Int) (seg : List Nat) (R : CH) (s : BufS) :
    BC2.readlineLocked n limit seg R s =
      let s1 : BufS := if n > 0 then { s with pos := s.pos + n } else s
      match (if s1.writable then BC2.flushRewind R s1 else (s1, .ok ())) with
      | (s2, .error e) => (s2, .error e)
      | (s2, .ok ()) =>
        BC2.readlineLoop (BC2.fuelOf s2) (if n > 0 ∧ limit ≥ 0 then limit - n else limit)
          (if n > 0 then seg else []) R s2 := by
  unfold BC2.readlineLocked
  by_cases hp : n > 0
  · simp only [hp, ite_true, true_and, BC2.bind_def, BC2.mod, BC2.get_apply]
    by_cases hw : s.writable = true
    · simp only [hw, ite_true, BC2.bind_def]
      rcases BC2.flushRewind R _ with ⟨s2, e | u⟩ <;> rfl
    · have e1 : (if ({ s with pos := s.pos + n } : BufS).writable = true then
          BC2.flushRewind R { s with pos := s.pos + n } else ({ s with pos := s.pos + n }, Except.ok ())) =
          ({ s with pos := s.pos + n }, .ok ()) := if_neg hw
      rw [e1]
      simp only [hw, Bool.false_eq_true, ite_false, BC2.pure_apply, BC2.get_apply, BC2.bind_def]
  · simp only [hp, ite_false, false_and, BC2.bind_def, BC2.pure_apply, BC2.get_apply]
    by_cases hw : s.writable = true
    · simp only [hw, ite_true, BC2.bind_def]
      rcases BC2.flushRewind R _ with ⟨s2, e | u⟩ <;> rfl
    · have e1 : (if s.writable = true then BC2.flushRewind R s else (s, Except.ok ())) = (s, .ok ()) := if_neg hw
      rw [e1]
      simp only [hw, Bool.false_eq_true, ite_false, BC2.pure_apply, BC2.get_apply, BC2.bind_def]

theorem readlineRaw_result (limit : Int) (R : CH) (s s' : BufS) (r : List Nat)
    (h : BC2.readlineRaw limit R s = (s', .ok r)) :
    10 ∉ r.dropLast ∧ (0 ≤ limit → (r.length : Int) ≤ limit) := by
  unfold BC2.readlineRaw at h
  obtain ⟨s1, u, -, h⟩ := BC2.bind_ok h
  obtain ⟨s2, s2', hg, h⟩ := BC2.bind_ok h
  simp only [BC2.get_apply, Prod.mk.injEq, Except.ok.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  obtain ⟨s3, u3, -, h⟩ := BC2.bind_ok h
  generalize hm : (if limit ≥ 0 ∧ BC2.readahead s1 > limit then limit else BC2.readahead s1) = m at h
  have hml : 0 ≤ limit → m ≤ limit := by intro hl; rw [← hm]; split <;> omega
  have hseg := slice_len s1.buffer s1.pos.toNat m
  dsimp only at h
  rcases hf : findIdx? (slice s1.buffer s1.pos.toNat m.toNat) 10 with _ | i
  · simp only [hf] at h
    have hno := findIdx_none _ 10 hf
    split at h
    · obtain ⟨s5, u5, -, h⟩ := BC2.bind_ok h
      have := BC2.pure_ok h; subst this
      exact ⟨fun hmem => hno (mem_dropLast hmem), fun hl => by omega⟩
    · next hnl =>
      obtain ⟨t1, t2, h⟩ := locked_ok _ R _ _ _ h
      rw [readlineLocked_eq] at h
      dsimp only at h
      split at h
      · simp at h
      · next s4 hfl =>
        have hacc : 10 ∉ (if m > 0 then slice s1.buffer s1.pos.toNat m.toNat else []) := by
          split
          · exact hno
          · simp
        obtain ⟨h1, h2⟩ := readlineLoop_result _ _ _ R _ _ _ hacc h
        refine ⟨h1, fun hl => ?_⟩
        by_cases hp : m > 0
        · have := h2 (by simp only [hp, true_and]; split <;> omega)
          simp only [hp, ite_true, true_and] at this
          split at this <;> omega
        · have := h2 (by simp only [hp, false_and, ite_false]; omega)
          simp only [hp, ite_false, false_and, List.length_nil] at this
          omega
  · simp only [hf] at h
    obtain ⟨s5, u5, -, h⟩ := BC2.bind_ok h
    have := BC2.pure_ok h; subst this
    have := take_line _ i hf [] (by simp)
    refine ⟨by simpa using this, fun hl => ?_⟩
    have := findIdx_some _ 10 i hf
    simp only [List.length_take]
    omega


theorem bufReadlineRaw_eq (limit : Int) (R : CH) (s : BufS) :
    BC2.readlineRaw limit R s =
      match BC2.checkClosed "readline of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        let n := if limit ≥ 0 ∧ BC2.readahead s1 > limit then limit else BC2.readahead s1
        match BC2.bufCopy s1.pos n R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok ()) =>
          let seg := slice s1.buffer s1.pos.toNat n.toNat
          match findIdx? seg 10 with
          | some i => ({ s2 with pos := s2.pos + i + 1 }, .ok (seg.take (i + 1)))
          | none =>
            if n = limit then ({ s2 with pos := s2.pos + n }, .ok seg)
            else BC2.locked (BC2.readlineLocked n limit seg) R s2 := by
  unfold BC2.readlineRaw
  rw [BC2.bind_def]
  rcases BC2.checkClosed "readline of closed file" R s with ⟨s1, e | u⟩
  · rfl
  · simp only [BC2.bind_def, BC2.get_apply]
    rcases BC2.bufCopy _ _ R s1 with ⟨s2, e | u⟩
    · rfl
    · dsimp only
      rcases findIdx? (slice s1.buffer s1.pos.toNat
        (if limit ≥ 0 ∧ BC2.readahead s1 > limit then limit else BC2.readahead s1).toNat) 10 with _ | i
      · dsimp only
        by_cases hq : (if limit ≥ 0 ∧ BC2.readahead s1 > limit then limit else BC2.readahead s1) = limit
        · rw [if_pos hq, if_pos hq]; simp [BC2.mod, BC2.bind_def, BC2.pure_apply]
        · rw [if_neg hq, if_neg hq]
      · simp [BC2.mod, BC2.bind_def, BC2.pure_apply]

theorem readlineLoop_step (fuel : Nat) (limit : Int) (acc : List Nat) (R : CH) (s : BufS) :
    BC2.readlineLoop (fuel + 1) limit acc R s =
      match BC2.fillBuffer R { s with readEnd := -1 } with
      | (s2, .error e) => (s2, .error e)
      | (s2, .ok n) =>
        if n ≤ 0 then (s2, .ok acc) else
        let m := if limit ≥ 0 ∧ n > limit then limit else n
        match BC2.bufCopy 0 m R s2 with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok ()) =>
          let seg := slice s3.buffer 0 m.toNat
          match findIdx? seg 10 with
          | some i => ({ s3 with pos := i + 1 }, .ok (acc ++ seg.take (i + 1)))
          | none =>
            if m = limit then ({ s3 with pos := m }, .ok (acc ++ seg))
            else BC2.readlineLoop fuel (if limit ≥ 0 then limit - m else limit) (acc ++ seg) R s3 := by
  rw [BC2.readlineLoop]
  simp only [BC2.resetRead, BC2.mod, BC2.bind_def]
  rcases BC2.fillBuffer R _ with ⟨s2, e | n⟩
  · rfl
  · dsimp only
    by_cases hn : n ≤ 0
    · simp [hn, BC2.pure_apply]
    · simp only [hn, ite_false, BC2.bind_def]
      rcases BC2.bufCopy _ _ R s2 with ⟨s3, e | u⟩
      · rfl
      · simp only [BC2.get_apply]
        rcases findIdx? (slice s3.buffer 0
          (if limit ≥ 0 ∧ n > limit then limit else n).toNat) 10 with _ | i
        · dsimp only
          by_cases hq : (if limit ≥ 0 ∧ n > limit then limit else n) = limit
          · rw [if_pos hq, if_pos hq]; simp [BC2.mod, BC2.bind_def, BC2.pure_apply]
          · rw [if_neg hq, if_neg hq]
        · simp [BC2.bind_def, BC2.pure_apply, BC2.mod]

theorem stepOp_readline (n : Option Int) (R : CH) (s : BufS) (hr : s.readable = true) :
    BC2.stepOp (.readline n) R s =
      match optSsize (-1) n with
      | .error e => (s, .error e)
      | .ok l =>
        if s.ok then
          match BC2.readlineRaw l R s with
          | (s1, .error e) => (s1, .error e)
          | (s1, .ok r) => (s1, .ok (.bytes r))
        else (s, .error (BC2.initErr s)) := by
  simp only [BC2.stepOp, BC2.bind_def, BC2.get_apply, hr, Bool.not_true, Bool.false_eq_true, ite_false]
  rcases optSsize (-1) n with e | l
  · rfl
  · simp only [BC2.wrapArg]
    by_cases hk : s.ok = true
    · simp only [hk, ite_true, BC2.bind_def, BC2.checkInit_ok R s hk]
      rcases BC2.readlineRaw l R s with ⟨s1, e | r⟩ <;> rfl
    · have hk' : s.ok = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ite_false, BC2.bind_def, BC2.checkInit_err R s hk']


/-- `_io__Buffered_readline_impl` (bufferedio.c:1320-1326) with its converter and
`_buffered_readline` (:1205-1311), whole body, for every state, limit and re-entry handler:

1. on a readable object, `readline(size)`: `_Py_convert_optional_to_ssize_t` (`None` is -1, an
   int outside `Py_ssize_t` raises `OverflowError("cannot fit 'int' into an index-sized
   integer")`), then `CHECK_INITIALIZED` (:1324), then `_buffered_readline` (:1325), its bytes
   returned;
2. `CHECK_CLOSED`, the unlocked scan of at most `limit` buffered bytes (`limit >= 0`): the line
   through a newline, or those bytes when there are `limit` of them, `pos` advanced past what is
   returned; else the locked part;
3. the locked part: the buffered bytes are the first chunk, a writable object flushes and
   rewinds, then the loop;
4. one pass of the loop: the read buffer dropped, a fill (failure propagates; 0 or `None` ends
   it with the chunks so far), at most `limit` new bytes scanned: the line through a newline
   (`pos` after it), or `limit` reached (`pos = n`), or a new chunk and the next pass with
   `limit - n`;
5. whatever it returns contains no newline before its last byte, and at most `limit` bytes
   when `limit >= 0`. -/
def ReadlineCSpec : Prop :=
  (∀ (n : Option Int) (R : CH) (s : BufS), s.readable = true →
    BC2.stepOp (.readline n) R s =
      match optSsize (-1) n with
      | .error e => (s, .error e)
      | .ok l =>
        if s.ok then
          match BC2.readlineRaw l R s with
          | (s1, .error e) => (s1, .error e)
          | (s1, .ok r) => (s1, .ok (.bytes r))
        else (s, .error (BC2.initErr s))) ∧
  (∀ (limit : Int) (R : CH) (s : BufS),
    BC2.readlineRaw limit R s =
      match BC2.checkClosed "readline of closed file" R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        let n := if limit ≥ 0 ∧ BC2.readahead s1 > limit then limit else BC2.readahead s1
        match BC2.bufCopy s1.pos n R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok ()) =>
          let seg := slice s1.buffer s1.pos.toNat n.toNat
          match findIdx? seg 10 with
          | some i => ({ s2 with pos := s2.pos + i + 1 }, .ok (seg.take (i + 1)))
          | none =>
            if n = limit then ({ s2 with pos := s2.pos + n }, .ok seg)
            else BC2.locked (BC2.readlineLocked n limit seg) R s2) ∧
  (∀ (n limit : Int) (seg : List Nat) (R : CH) (s : BufS),
    BC2.readlineLocked n limit seg R s =
      let s1 : BufS := if n > 0 then { s with pos := s.pos + n } else s
      match (if s1.writable then BC2.flushRewind R s1 else (s1, .ok ())) with
      | (s2, .error e) => (s2, .error e)
      | (s2, .ok ()) =>
        BC2.readlineLoop (BC2.fuelOf s2) (if n > 0 ∧ limit ≥ 0 then limit - n else limit)
          (if n > 0 then seg else []) R s2) ∧
  (∀ (fuel : Nat) (limit : Int) (acc : List Nat) (R : CH) (s : BufS),
    BC2.readlineLoop (fuel + 1) limit acc R s =
      match BC2.fillBuffer R { s with readEnd := -1 } with
      | (s2, .error e) => (s2, .error e)
      | (s2, .ok n) =>
        if n ≤ 0 then (s2, .ok acc) else
        let m := if limit ≥ 0 ∧ n > limit then limit else n
        match BC2.bufCopy 0 m R s2 with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok ()) =>
          let seg := slice s3.buffer 0 m.toNat
          match findIdx? seg 10 with
          | some i => ({ s3 with pos := i + 1 }, .ok (acc ++ seg.take (i + 1)))
          | none =>
            if m = limit then ({ s3 with pos := m }, .ok (acc ++ seg))
            else BC2.readlineLoop fuel (if limit ≥ 0 then limit - m else limit) (acc ++ seg) R s3) ∧
  (∀ (limit : Int) (R : CH) (s s' : BufS) (r : List Nat),
    BC2.readlineRaw limit R s = (s', .ok r) →
    10 ∉ r.dropLast ∧ (0 ≤ limit → (r.length : Int) ≤ limit))

theorem readlineCSpec_proven : ReadlineCSpec :=
  ⟨stepOp_readline, bufReadlineRaw_eq, readlineLocked_eq, readlineLoop_step, readlineRaw_result⟩

end PyLean.PyIO
