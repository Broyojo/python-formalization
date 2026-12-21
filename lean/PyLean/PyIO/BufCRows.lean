import PyLean.PyIO.BufLock
import PyLean.PyIO.BufOps

/-!
Whole-body statements for the helpers and small methods of
`Modules/_io/bufferedio.c` (3.15.2) over the C model `BC2` (`PyIO/BufC.lean`):
`_buffered_raw_tell`, `_buffered_raw_seek`, `_io__Buffered_tell_impl`,
`_io__Buffered_simple_flush_impl`, `buffered_closed`, `_io__Buffered_closed_get_impl`,
the inquiries `seekable`/`readable`/`writable`, `_bufferedreader_reset_buf`,
`_bufferedwriter_reset_buf` and `_bufferedreader_read_fast`.

Each statement gives the exact final state and result for every state whose raw stream
is attached and has no re-entering hooks, quantified over every answer of the raw call
(an exception of any class, a `str`, any int, in or out of the `Py_off_t` range), plus
what holds for every hook and handler where the body allows it. The raw stream is the
harness raw of `PyIO/BufRaw.lean`: its answers are its script, so a statement over the
script is a statement over every answer.
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

namespace BC2

theorem callback_nohook' (c : RCall) (R : CH) (s : BufS) (hh : s.raw.hooks = []) :
    callback c R s = ({ s with raw := (s.raw.enter c).1 }, .ok ()) := callback_nohook c R s hh

theorem onRawObjArgs_attached {α : Type} (c : RCall) (f : Raw → Raw × α) (R : CH) (s : BufS)
    (hd : s.rawNull = false) : onRawObjArgs c f R s = onRaw c f R s := by
  unfold onRawObjArgs
  rw [bind_of_ok (get_apply R s)]
  simp [hd]

theorem onRaw_null {α : Type} (c : RCall) (f : Raw → Raw × α) (R : CH) (s : BufS)
    (hd : s.rawNull = true) : onRaw c f R s = ({ s with crashed := true }, .error crashErr) := by
  unfold onRaw
  rw [bind_of_ok (get_apply R s)]
  simp [hd, crash, bind_def, mod, thr]

theorem enter_tick (r : Raw) (c : RCall) : (r.enter c).1 = { r with tick := r.tick + 1, log := r.log ++ [c] } := rfl

theorem checkPos_ok {v : IRes} {R : CH} {s s' : BufS} {n : Int} (h : checkPos v R s = (s', .ok n)) :
    0 ≤ n ∧ InSsize n ∧ s' = { s with absPos := n } := by
  cases v with
  | wrong => simp [checkPos, thr] at h
  | int m =>
    by_cases h1 : InSsize m <;> by_cases h2 : m < 0 <;>
      simp [checkPos, asOff, h1, h2, bind_def, thr, mod, pure_apply] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, h1, rfl⟩

theorem inquiry_nohook (c : RCall) (flag : Raw → Bool) (R : CH) (s : BufS)
    (hd : s.rawNull = false) (hh : s.raw.hooks = []) :
    inquiry c flag R s =
      ({ s with raw := ((s.raw.enter c).1.inquire (flag (s.raw.enter c).1)).1 },
       ((s.raw.enter c).1.inquire (flag (s.raw.enter c).1)).2) := by
  unfold inquiry
  rw [bind_of_ok (onRaw_nohook _ _ R s hd hh)]
  rfl

end BC2

/-! ## `_buffered_raw_tell` and `_buffered_raw_seek` -/

/-- What `_buffered_raw_tell` and `_buffered_raw_seek` do with the raw's answer `a`, the raw
being `r` after the call (bufferedio.c:788-801 and :818-834): an exception propagates and is
remembered with its class's MRO for `_buffered_check_blocking_error`; a `str` fails
`PyNumber_AsOff_t` with `TypeError`; an int outside `Py_off_t` fails it with
`ValueError('cannot fit 'int' into an offset-sized integer')`; a negative one raises
`OSError('Raw stream returned invalid position <n>')`; otherwise `abs_pos` becomes it and it
is returned. -/
def rawPosOutcome (s : BufS) (r : Raw) : Py IRes → BufS × Py Int
  | .error e => ({ s with raw := r, rawExc := some (e, r.excMro) }, .error e)
  | .ok .wrong => ({ s with raw := r }, .error strIndexErr)
  | .ok (.int n) =>
    if ¬InSsize n then ({ s with raw := r }, .error (.valueError "cannot fit 'int' into an offset-sized integer"))
    else if n < 0 then ({ s with raw := r }, .error (osError s!"Raw stream returned invalid position {n}"))
    else ({ s with raw := r, absPos := n }, .ok n)

/-- `_buffered_raw_tell` (bufferedio.c:784-802) and `_buffered_raw_seek` (:805-835):

1. with an attached raw that has no hooks, exactly one call `raw.tell()` (resp.
   `raw.seek(target, whence)`), logged with its arguments, and the outcome
   `rawPosOutcome` of its answer, for every answer the raw's script gives (an
   exception of any class, `str`, any int);
2. for every state, hook and handler, a success returns `n` with `0 <= n`, `n` within
   `Py_off_t`, and leaves `abs_pos = n`;
3. with `self->raw == NULL` (after `detach`), `raw_tell` reads `Py_TYPE(NULL)` (the
   process dies) while `raw_seek` goes through `PyObject_CallMethodObjArgs`, whose `NULL`
   check raises `SystemError('null argument to internal routine')` and changes nothing.

Wrong functions that fail: one that sets `abs_pos` before the checks (1, error branches
keep it), one that accepts a negative position (1, 2), one that returns the raw's
position without updating `abs_pos` (2), one that maps `str` to `ValueError` (1). -/
def RawPosSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.rawNull = false → s.raw.hooks = [] →
    let r := (s.raw.enter .tell).1.tell
    BC2.rawTell R s = rawPosOutcome s r.1 r.2) ∧
  (∀ (R : CH) (s : BufS) (t w : Int), s.rawNull = false → s.raw.hooks = [] →
    let r := (s.raw.enter (.seek t w)).1.seek t w
    BC2.rawSeek t w R s = rawPosOutcome s r.1 r.2) ∧
  (∀ (R : CH) (s s' : BufS) (n : Int), BC2.rawTell R s = (s', .ok n) →
    0 ≤ n ∧ InSsize n ∧ s'.absPos = n) ∧
  (∀ (R : CH) (s s' : BufS) (t w n : Int), BC2.rawSeek t w R s = (s', .ok n) →
    0 ≤ n ∧ InSsize n ∧ s'.absPos = n) ∧
  (∀ (R : CH) (s : BufS), s.rawNull = true →
    BC2.rawTell R s = ({ s with crashed := true }, .error crashErr)) ∧
  (∀ (R : CH) (s : BufS) (t w : Int), s.rawNull = true →
    BC2.rawSeek t w R s = (s, .error (.named "SystemError" "null argument to internal routine")))

theorem rawPosOutcome_eq (s : BufS) (r : Raw) (a : Py IRes) (R : CH) :
    (match a with
      | .error e => do
        BC2.mod fun s => { s with rawExc := some (e, s.raw.excMro) }
        BC2.thr e
      | .ok v => BC2.checkPos v) R { s with raw := r } = rawPosOutcome s r a := by
  rcases a with e | (n | _)
  · rfl
  · simp only [rawPosOutcome, BC2.checkPos, BC2.asOff]
    by_cases h1 : InSsize n
    · simp only [h1, ite_true, not_true_eq_false, ite_false]
      rw [BC2.bind_of_ok (BC2.pure_apply _ _ _)]
      by_cases h2 : n < 0
      · simp [h2, BC2.bind_def, BC2.thr]
      · simp only [h2, ite_false]
        rfl
    · simp [h1, BC2.bind_def, BC2.thr]
  · rfl

theorem rawTell_nohook (R : CH) (s : BufS) (hd : s.rawNull = false) (hh : s.raw.hooks = []) :
    BC2.rawTell R s = rawPosOutcome s ((s.raw.enter .tell).1.tell).1 ((s.raw.enter .tell).1.tell).2 := by
  unfold BC2.rawTell
  rw [BC2.bind_of_ok (BC2.onRaw_nohook _ _ R s hd hh)]
  exact rawPosOutcome_eq _ _ _ R

theorem rawSeek_nohook (R : CH) (s : BufS) (t w : Int) (hd : s.rawNull = false) (hh : s.raw.hooks = []) :
    BC2.rawSeek t w R s =
      rawPosOutcome s ((s.raw.enter (.seek t w)).1.seek t w).1 ((s.raw.enter (.seek t w)).1.seek t w).2 := by
  unfold BC2.rawSeek
  rw [BC2.bind_of_ok ((BC2.onRawObjArgs_attached _ _ R s hd).trans (BC2.onRaw_nohook _ _ R s hd hh))]
  exact rawPosOutcome_eq _ _ _ R

theorem rawPos_ok_of {m : BM (Py IRes)} {R : CH} {s s' : BufS} {n : Int}
    (h : (do
      let r ← m
      match r with
      | .error e => do
        BC2.mod fun s => { s with rawExc := some (e, s.raw.excMro) }
        BC2.thr e
      | .ok v => BC2.checkPos v) R s = (s', .ok n)) : 0 ≤ n ∧ InSsize n ∧ s'.absPos = n := by
  obtain ⟨s1, a, -, h⟩ := BC2.bind_ok h
  rcases a with e | v
  · obtain ⟨s2, u, -, h⟩ := BC2.bind_ok h
    simp [BC2.thr] at h
  · obtain ⟨h1, h2, rfl⟩ := BC2.checkPos_ok h
    exact ⟨h1, h2, rfl⟩

theorem rawPosSpec_proven : RawPosSpec := by
  refine ⟨fun R s hd hh => rawTell_nohook R s hd hh, fun R s t w hd hh => rawSeek_nohook R s t w hd hh,
    ?_, ?_, ?_, ?_⟩
  · intro R s s' n h
    exact rawPos_ok_of (m := BC2.onRaw .tell Raw.tell) h
  · intro R s s' t w n h
    exact rawPos_ok_of (m := BC2.onRawObjArgs (.seek t w) (fun r => r.seek t w)) h
  · intro R s hd
    unfold BC2.rawTell
    rw [BC2.bind_err (BC2.onRaw_null _ _ R s hd)]
  · intro R s t w hd
    simp [BC2.rawSeek, BC2.onRawObjArgs, BC2.bind_def, BC2.get, BC2.thr, hd]

/-! ## `_io__Buffered_tell_impl` -/

/-- `_io__Buffered_tell_impl` (bufferedio.c:1335-1351): no lock; `CHECK_INITIALIZED`
(`ValueError('raw stream has been detached')` after `detach`, else 'I/O operation on
uninitialized object', :1340), then `_buffered_raw_tell` (:1341-1343), then `pos -=
RAW_OFFSET(self)` of the state after the call (:1344), computed in `Py_off_t` and so wrapped
to 64 bits (`BC2.offWrap`: CPython builds with `-fno-strict-overflow`), then clamped at 0
(GH-95782, :1346-1348). With an attached raw that has no hooks, for every answer of
`raw.tell()`: its failure (`rawPosOutcome`) propagates; a position `p` gives
`max(wrap(p - RAW_OFFSET), 0)` with `abs_pos = p` and nothing else changed. For every hook and
handler a success is a non-negative int.

`RAW_OFFSET` is negative exactly when a write buffer holds bytes past `raw_pos`, so a raw
position near `2**63 - 1` wraps to a negative value, which the clamp turns into 0
(`tellAdjusted_refuted` below, bug `pyio-buffered-tell-offset-wrap`).

Wrong functions that fail: returning the raw position (no `RAW_OFFSET`), not clamping,
clamping the raw position instead of the difference, subtracting in unbounded integers
(`2**63 + 9` where C gives 0: `tellAdjusted_refuted`), checking `closed` first (the raw
logs no `closed` read), raising on a detached object with the uninitialized message. -/
def TellCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.ok = false → BC2.tell R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true → s.rawNull = false → s.raw.hooks = [] →
    let r := (s.raw.enter .tell).1.tell
    BC2.tell R s =
      match rawPosOutcome s r.1 r.2 with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok p) =>
        let q := BC2.offWrap (p - BC2.rawOffset s)
        (s1, .ok (.int (if q < 0 then 0 else q)))) ∧
  (∀ (R : CH) (s s' : BufS) (v : Val), BC2.tell R s = (s', .ok v) → ∃ p : Int, v = .int p ∧ 0 ≤ p)

theorem rawOffset_absPos (s : BufS) (r : Raw) (n : Int) :
    BC2.rawOffset { s with raw := r, absPos := n } = BC2.rawOffset s := rfl

theorem tellCSpec_proven : TellCSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro R s hk
    simp [BC2.tell, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk]
  · intro R s hk hd hh
    simp only [BC2.tell, BC2.checkInit, BC2.bind_def, BC2.get, hk, Bool.not_true, Bool.false_eq_true,
      ite_false, BC2.pure_apply]
    rw [rawTell_nohook R s hd hh]
    generalize (s.raw.enter .tell).1.tell = r
    rcases r with ⟨r, e | (n | _)⟩
    · rfl
    · by_cases h1 : InSsize n <;> by_cases h2 : n < 0 <;>
        simp [rawPosOutcome, h1, h2, BC2.bind_def, BC2.get, BC2.pure_apply, BC2.rawOffset,
          BC2.validRead, BC2.validWrite]
    · rfl
  · intro R s s' v h
    obtain ⟨s1, u, -, h⟩ := BC2.bind_ok h
    obtain ⟨s2, p, -, h⟩ := BC2.bind_ok h
    obtain ⟨s3, t, -, h⟩ := BC2.bind_ok h
    have := BC2.pure_ok h
    subst this
    refine ⟨_, rfl, ?_⟩
    split <;> omega

/-- "`tell()` is the raw position adjusted by what is buffered": for every initialized state
with an attached raw that has no hooks, when `raw.tell()` answers a valid position `p`
(`0 <= p <= 2**63 - 1`), `tell()` returns `max(p - RAW_OFFSET, 0)`, `RAW_OFFSET` being
`raw_pos - pos` while a buffer is valid (Doc/library/io.rst, IOBase.tell: 'Return the current
stream position'; `_pyio`'s `BufferedWriter.tell`, Lib/_pyio.py:1317-1318, returns
`raw.tell() + len(self._write_buf)`).

Refuted: a `BufferedWriter` holding 10 bytes (`pos = 10`, `raw_pos = 0`, `write_end = 10`, so
`RAW_OFFSET = -10`) over a raw whose `tell()` answers `2**63 - 1` makes `pos -= RAW_OFFSET`
wrap to `-2**63 + 9`, which the GH-95782 clamp turns into 0; the statement says `2**63 + 9`
(what `_pyio` returns). -/
def TellAdjusted : Prop := ∀ (R : CH) (s : BufS) (p : Int), s.ok = true → s.rawNull = false →
  s.raw.hooks = [] → (s.raw.enter .tell).1.tell.2 = .ok (.int p) → 0 ≤ p → p ≤ ssizeMax →
  (BC2.tell R s).2 = .ok (.int (max (p - BC2.rawOffset s) 0))

/-- The counterexample's writer: `BufferedWriter(raw, 16)` after `write(b'x' * 10)` (the
fast path, bufferedio.c:2110-2126, leaves `pos = 10`, `raw_pos = 0`, `write_pos = 0`, `write_end = 10`),
over a raw whose next `tell()` answers `2**63 - 1`. -/
def wrapWriter : BufS :=
  { raw := { data := [], pos := 0, rs := [], ws := [], ss := [.bad (2 ^ 63 - 1)], excMro := [],
             cs := [], qs := [], flushRet := none, canRead := false, canWrite := true,
             canSeek := true, closed := false, closeFail := none, hooks := [], tick := 0, log := [] }
    ok := true, detached := false, rawNull := false, readable := false, writable := true,
    locked := false, absPos := 0, hasBuf := true, buffer := List.replicate 16 120, pos := 10,
    rawPos := 0, readEnd := -1, writePos := 0, writeEnd := 10, size := 16, rawExc := none,
    crashed := false, lockGen := 0, bufGen := 0, mask := 15, blocked := false, corrupt := false,
    allocLimit := testAllocLimit }

theorem wrapWriter_tell (R : CH) : (BC2.tell R wrapWriter).2 = .ok (.int 0) := by
  have h := tellCSpec_proven.2.1 R wrapWriter rfl rfl rfl
  rw [h]
  rfl

theorem tellAdjusted_refuted : ¬TellAdjusted := by
  intro h
  have h1 := h (fun _ s => (s, .ok .none)) wrapWriter (2 ^ 63 - 1) rfl rfl rfl rfl (by decide)
    (by decide)
  have h0 := h1.symm.trans (wrapWriter_tell _)
  have h2 : max ((2 : Int) ^ 63 - 1 - BC2.rawOffset wrapWriter) 0 = 2 ^ 63 + 9 := by decide
  rw [h2] at h0
  injection h0 with h3
  injection h3 with h4
  injection h4 with h5
  revert h5
  decide

/-! ## `simple_flush`, `buffered_closed`, `closed` and the inquiries -/

/-- The forwarding methods of a buffered object, `_io__Buffered_simple_flush_impl`
(`BufferedReader.flush`, bufferedio.c:513-518), `_io__Buffered_closed_get_impl` (:541-546),
`_io__Buffered_seekable_impl` (:640-645), `_io__Buffered_readable_impl` (:653-658) and
`_io__Buffered_writable_impl` (:666-671), and the helper `buffered_closed` (:521-532):

1. before `__init__` succeeded, or after `detach`, each raises the `CHECK_INITIALIZED`
   `ValueError` (:516, :525, :544, :643, :656, :669) with no call: 'raw stream has been
   detached' after `detach`, else 'I/O operation on uninitialized object' (`readable` on the
   types that list it, a reader or a random; `writable` on a writer or a random);
2. otherwise each makes exactly one call on the raw stream, logged, with no `closed` check,
   no lock and no other change:
   * `flush()` returns the raw's answer as it is (`None`, or the int its script returns: not
     replaced by `None`) or the exception of a closed raw;
   * `seekable()`/`readable()`/`writable()` return the raw's `bool` or `int` (not converted to
     `bool`) or exception;
   * the `closed` getter returns the object `raw.closed` returned, whatever it is (a `bool`,
     honest or a lie, an int, `None`, bytes, a str, an object whose `__bool__` raises), or the
     property's exception;
   * `buffered_closed` reads `raw.closed` (its exception propagates) and then takes
     `PyObject_IsTrue` of the object (`Raw.truth`: `5` is true, `0`, `None`, `b''` false), whose
     `__bool__` exception propagates too.

The readable/writable rows are the types that list them: a reader's `readable` and a
writer's `writable` (a writer has no `readable` and answers `_IOBase`'s `False`).
Wrong functions that fail: a flush that returns `None` (2, `flushRet = some v`), one that
checks `closed` first (2, the log has no `closed` entry), an inquiry that converts to
`bool` (2, an `int` answer), a `closed` getter that returns `bool(raw.closed)` (2, `.obj (.int
5)` must come back as `5`; a `badBool` object must not raise), a `buffered_closed` testing
`res == Py_True` (2, `5` is closed) or treating a raising `__bool__` as open (2), a `readable`
or `writable` that skips `CHECK_INITIALIZED` (1). -/
def ForwardCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.ok = false →
    BC2.simpleFlush R s = (s, .error (BC2.initErr s)) ∧
    BC2.bufferedClosed R s = (s, .error (BC2.initErr s)) ∧
    BC2.stepOp .closed R s = (s, .error (BC2.initErr s)) ∧
    BC2.stepOp .seekable R s = (s, .error (BC2.initErr s)) ∧
    (s.readable = true → BC2.stepOp .readable R s = (s, .error (BC2.initErr s))) ∧
    (s.writable = true → BC2.stepOp .writable R s = (s, .error (BC2.initErr s)))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true → s.rawNull = false → s.raw.hooks = [] →
    BC2.simpleFlush R s =
      (let r := (s.raw.enter .flush).1.flush; ({ s with raw := r.1 }, r.2)) ∧
    BC2.bufferedClosed R s =
      (let r := (s.raw.enter .closed).1.closedAttr
       match r.2 with
       | .error e => ({ s with raw := r.1 }, .error e)
       | .ok o => ({ s with raw := (r.1.truth o).1 }, (r.1.truth o).2)) ∧
    BC2.stepOp .closed R s =
      (let r := (s.raw.enter .closed).1.closedAttr; ({ s with raw := r.1 }, r.2.map CObj.toVal)) ∧
    BC2.stepOp .seekable R s =
      (let r := (s.raw.enter .seekable).1.inquire (s.raw.enter .seekable).1.canSeek
       ({ s with raw := r.1 }, r.2.map QAns.val)) ∧
    (s.readable = true → BC2.stepOp .readable R s =
      (let r := (s.raw.enter .readable).1.inquire (s.raw.enter .readable).1.canRead
       ({ s with raw := r.1 }, r.2.map QAns.val))) ∧
    (s.writable = true → BC2.stepOp .writable R s =
      (let r := (s.raw.enter .writable).1.inquire (s.raw.enter .writable).1.canWrite
       ({ s with raw := r.1 }, r.2.map QAns.val))))

theorem forwardCSpec_proven : ForwardCSpec := by
  constructor
  · intro R s hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [BC2.simpleFlush, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk]
    · simp [BC2.bufferedClosed, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk]
    · simp [BC2.stepOp, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk]
    · simp [BC2.stepOp, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk]
    · intro hr
      simp [BC2.stepOp, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk, hr]
    · intro hw
      simp [BC2.stepOp, BC2.checkInit, BC2.bind_def, BC2.get, BC2.thr, hk, hw]
  · intro R s hk hd hh
    have hon : ∀ {α : Type} (c : RCall) (f : Raw → Raw × α),
        BC2.onRaw c f R s = ({ s with raw := (f (s.raw.enter c).1).1 }, .ok (f (s.raw.enter c).1).2) :=
      fun c f => BC2.onRaw_nohook c f R s hd hh
    have hci : BC2.checkInit R s = (s, .ok ()) := by
      simp [BC2.checkInit, BC2.bind_def, BC2.get, hk, BC2.pure_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [BC2.simpleFlush]
      rw [BC2.bind_of_ok hci, BC2.bind_of_ok (hon _ _)]
      rfl
    · simp only [BC2.bufferedClosed]
      rw [BC2.bind_of_ok hci, BC2.bind_of_ok (hon _ _)]
      generalize ((s.raw.enter .closed).1.closedAttr) = r
      rcases r with ⟨r, e | o⟩ <;> rfl
    · simp only [BC2.stepOp]
      rw [BC2.bind_of_ok (BC2.get_apply R s)]
      rw [BC2.bind_of_ok hci, BC2.bind_of_ok (hon _ _)]
      generalize ((s.raw.enter .closed).1.closedAttr) = r
      rcases r with ⟨r, e | b⟩ <;> rfl
    · simp only [BC2.stepOp]
      rw [BC2.bind_of_ok (BC2.get_apply R s)]
      rw [BC2.bind_of_ok hci]
      rw [BC2.bind_def, BC2.inquiry_nohook _ _ R s hd hh]
      generalize ((s.raw.enter .seekable).1.inquire (s.raw.enter .seekable).1.canSeek) = r
      rcases r with ⟨r, e | b⟩ <;> rfl
    · intro hr
      simp only [BC2.stepOp]
      rw [BC2.bind_of_ok (BC2.get_apply R s)]
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [BC2.bind_of_ok hci]
      rw [BC2.bind_def, BC2.inquiry_nohook _ _ R s hd hh]
      generalize ((s.raw.enter .readable).1.inquire (s.raw.enter .readable).1.canRead) = r
      rcases r with ⟨r, e | b⟩ <;> simp [hr, Except.map, BC2.pure_apply]
    · intro hw
      simp only [BC2.stepOp]
      rw [BC2.bind_of_ok (BC2.get_apply R s)]
      simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [BC2.bind_of_ok hci]
      rw [BC2.bind_def, BC2.inquiry_nohook _ _ R s hd hh]
      generalize ((s.raw.enter .writable).1.inquire (s.raw.enter .writable).1.canWrite) = r
      rcases r with ⟨r, e | b⟩ <;> simp [hw, Except.map, BC2.pure_apply]

/-! ## `_bufferedreader_reset_buf`, `_bufferedwriter_reset_buf`, `_bufferedreader_read_fast` -/

/-- `_bufferedreader_reset_buf` (bufferedio.c:1578-1581) sets `read_end = -1` and nothing
else; `_bufferedwriter_reset_buf` (:1925-1929) sets `write_pos = 0`, `write_end = -1` and
nothing else. What that means for the macros: after the reader's reset the read buffer
is invalid (`VALID_READ_BUFFER` false), nothing is read ahead (`READAHEAD` 0) and
`RAW_OFFSET` counts only a valid write buffer; after the writer's, the write buffer is
invalid and `RAW_OFFSET` counts only a valid read buffer. Wrong functions that fail:
`read_end = 0` (the read buffer stays valid: `RAW_OFFSET` still counts it when
`raw_pos >= 0`), resetting `pos` too, `write_end = 0`. -/
def ResetSpec : Prop := ∀ (R : CH) (s : BufS),
  BC2.resetRead R s = ({ s with readEnd := -1 }, .ok ()) ∧
  BC2.validRead { s with readEnd := -1 } = false ∧
  BC2.readahead { s with readEnd := -1 } = 0 ∧
  BC2.rawOffset { s with readEnd := -1 } =
    (if BC2.validWrite s && decide (s.rawPos ≥ 0) then s.rawPos - s.pos else 0) ∧
  BC2.resetWrite R s = ({ s with writePos := 0, writeEnd := -1 }, .ok ()) ∧
  BC2.validWrite { s with writePos := 0, writeEnd := -1 } = false ∧
  BC2.rawOffset { s with writePos := 0, writeEnd := -1 } =
    (if BC2.validRead s && decide (s.rawPos ≥ 0) then s.rawPos - s.pos else 0)

theorem resetSpec_proven : ResetSpec := by
  intro R s
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;>
    simp [BC2.validRead, BC2.validWrite, BC2.readahead, BC2.rawOffset]

/-- `_bufferedreader_read_fast` (bufferedio.c:1782-1795), with the buffer allocated:
when `n` is at most `READAHEAD` it returns the `n` bytes at `pos` and advances `pos` by
`n`, with no call; otherwise it returns `None` (the caller's signal to take the slow
path) and changes nothing. With the buffer `NULL` (a re-entered `__init__` failed to
allocate one) and `n > 0` bytes to copy at `pos = 0`, `PyBytes_FromStringAndSize(NULL, n)`
makes `n` uninitialized bytes. Wrong functions that fail: returning the available
bytes when fewer than `n` are buffered (must be `None`), advancing `pos` by `READAHEAD`,
copying from 0 instead of `pos`. -/
def ReadFastSpec : Prop :=
  (∀ (R : CH) (s : BufS) (n : Int), s.hasBuf = true →
    BC2.readFast n R s =
      if n ≤ BC2.readahead s then
        ({ s with pos := s.pos + n }, .ok (some (slice s.buffer s.pos.toNat n.toNat)))
      else (s, .ok none)) ∧
  (∀ (R : CH) (s : BufS) (n : Int), s.hasBuf = false → s.pos = 0 → 0 < n → n ≤ BC2.readahead s →
    BC2.readFast n R s = ({ s with pos := n }, .ok (some (List.replicate n.toNat uninit))))

theorem readFastSpec_proven : ReadFastSpec := by
  constructor
  · intro R s n hb
    by_cases h : n ≤ BC2.readahead s
    · simp [BC2.readFast, BC2.bufBytes, BC2.bind_def, BC2.get, BC2.mod, BC2.pure_apply, h, hb]
    · simp [BC2.readFast, BC2.bind_def, BC2.get, BC2.pure_apply, h]
  · intro R s n hb hp hn h
    simp [BC2.readFast, BC2.bufBytes, BC2.bind_def, BC2.get, BC2.mod, BC2.pure_apply, h, hb, hp, hn]

end PyLean.PyIO
