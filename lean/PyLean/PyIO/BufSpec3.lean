import PyLean.PyIO.BufSpec2

/-!
`Lib/_pyio.py`, buffered streams, continued: `write` with `BufferedRandom`'s undo of
read-ahead and the `str` check, `seek` of readers and writers with the mixin's,
`truncate` of every kind, `BufferedRandom.readinto(1)`, and the inquiries that delegate
to the raw stream. Same conventions as `PyIO/BufSpec2.lean`.
-/

namespace PyLean.PyIO

open PyLean

theorem fuelOf_wl (s : BufP) (b : Bool) : BP2.fuelOf { s with wl := b } = BP2.fuelOf s := rfl
theorem fuelOf_rl (s : BufP) (b : Bool) : BP2.fuelOf { s with rl := b } = BP2.fuelOf s := rfl
theorem tail_rl (s : BufP) (b : Bool) : BP2.tail { s with rl := b } = BP2.tail s := rfl

theorem takeWhile_bar (a b : List Char) (h : '|' ∉ a) :
    (a ++ '|' :: b).takeWhile (· ≠ '|') = a := by
  induction a with
  | nil => simp
  | cons x t ih =>
    have hx : x ≠ '|' := fun hx => h (by simp [hx])
    have ht : '|' ∉ t := fun ht => h (by simp [ht])
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hx)]; simpa using ih ht

theorem dropWhile_bar (a b : List Char) (h : '|' ∉ a) :
    (a ++ '|' :: b).dropWhile (· ≠ '|') = '|' :: b := by
  induction a with
  | nil => simp
  | cons x t ih =>
    have hx : x ≠ '|' := fun hx => h (by simp [hx])
    have ht : '|' ∉ t := fun ht => h (by simp [ht])
    rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using hx)]; simpa using ih ht

/-- Reading the rendering back: `e.errno` and `e.strerror` of a `BlockingIOError` whose
errno prints as `en` and strerror as `se` are `en` and `se`, for every strerror text. -/
theorem excFields (cls en se wr : String) (h1 : '|' ∉ en.toList) (h2 : '|' ∉ wr.toList) :
    BP2.excErrno (.named cls (en ++ "|" ++ se ++ "|" ++ wr)) = en ∧
    BP2.excStrerror (.named cls (en ++ "|" ++ se ++ "|" ++ wr)) = se := by
  have hl : (en ++ "|" ++ se ++ "|" ++ wr).toList = en.toList ++ '|' :: (se.toList ++ '|' :: wr.toList) := by
    simp [String.toList_append]
  refine ⟨?_, ?_⟩
  · simp only [BP2.excErrno, BP2.fieldErrno, PyExc.message, hl, takeWhile_bar _ _ h1,
      String.ofList_toList]
  · simp only [BP2.excStrerror, BP2.fieldStrerror, PyExc.message, hl, dropWhile_bar _ _ h1]
    have hr : (List.drop 1 ('|' :: (se.toList ++ '|' :: wr.toList))).reverse =
        wr.toList.reverse ++ '|' :: se.toList.reverse := by simp
    have hw : '|' ∉ wr.toList.reverse := by simpa using h2
    rw [hr, dropWhile_bar _ _ hw]
    simp

/-- `write(b)` of a `BufferedWriter` or `BufferedRandom`, for every argument (bytes-like
or a `str`), state and raw stream: a `BufferedRandom` with read-ahead (a non-empty read
buffer) first undoes it under the read lock (held already: the thread hangs) with one call
`self.raw.seek(read_pos - len(read_buf), 1)` (:1481-1485), whose exception propagates
with the read buffer kept and whose answer is ignored; the read buffer is then emptied.
Then `BufferedWriter.write` refuses a `str` with `TypeError("can't write str to binary
stream")` (:1262-1263, after the undo, before the write lock), and otherwise is
`WriteWSpec`, where the `BlockingIOError` it raises carries `e.errno` and `e.strerror` of
the exception it caught: an `e` whose errno prints as `en` and strerror as `se` gives
exactly `en` and `se` (second conjunct; the flush's own gives `EAGAIN`). -/
def BufWriteSpec : Prop := (∀ (b : Option (List Nat)) (R : PH) (s : BufP),
  BP2.writeArg b R s =
    match (if s.kind = 2 ∧ s.readBuf ≠ [] then
        if s.rl then ({ s with hung := true }, .error hangErr) else
        relock false <|
        match BP2.rawSeekRaw ((s.readPos : Int) - s.readBuf.length) 1 R { s with rl := true } with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok _) => ({ s1 with readBuf := [], readPos := 0 }, .ok ())
      else (s, .ok ()) : BufP × Py Unit) with
    | (s0, .error e) => (s0, .error e)
    | (s0, .ok ()) =>
      match b with
      | none => (s0, .error (.typeError "can't write str to binary stream"))
      | some b => BP2.writeW b R s0) ∧
  (∀ (en se wr : String), '|' ∉ en.toList → '|' ∉ wr.toList →
    BP2.excErrno (.named "BlockingIOError" (en ++ "|" ++ se ++ "|" ++ wr)) = en ∧
    BP2.excStrerror (.named "BlockingIOError" (en ++ "|" ++ se ++ "|" ++ wr)) = se) ∧
  BP2.excErrno BP2.blockingNone = "EAGAIN" ∧
  BP2.excStrerror BP2.blockingNone = "write could not complete without blocking"

theorem bufWriteSpec_proven : BufWriteSpec := by
  refine ⟨?_, fun en se wr h1 h2 => excFields _ en se wr h1 h2, by decide, by decide⟩
  intro b R s
  simp only [BP2.writeArg, BP2.bind_def, BP2.get]
  by_cases hk : s.kind = 2 ∧ s.readBuf ≠ []
  · simp only [if_pos hk, withLock_r, relock, BP2.bind_def]
    by_cases hr : s.rl = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ite_false, BP2.bind_def, BP2.get]
      rcases BP2.rawSeekRaw _ 1 R _ with ⟨s1, e | v⟩
      · rfl
      · cases b <;> rfl
  · simp only [if_neg hk, BP2.pure_def]
    cases b <;> rfl

/-- A raw whose `closed`, read the second time (inside the flush of :1278, at :1301), raises
`BlockingIOError(errno.EIO, 'x')`: `write(b'abcdefg')` at size 4 raises
`BlockingIOError(EIO, 'x', 4)` and keeps `b'abcd'` (as 3.15.2 does: errno 5, strerror
'x', characters_written 4). -/
def eioRaw : Raw :=
  { data := [], pos := 0, rs := [], ws := [], ss := [], excMro := [],
    cs := [.ok, .raise "BlockingIOError" "EIO|x|unset" []], qs := [], flushRet := none,
    canRead := false, canWrite := true, canSeek := false, closed := false, closeFail := none,
    hooks := [], tick := 0, log := [] }

def eioState : BufP :=
  { raw := eioRaw, detached := false, kind := 1, size := 4, readBuf := [], readPos := 0,
    writeBuf := [], rl := false, wl := false, hung := false }

theorem write_reraises_eio (R : PH) :
    (BP2.write [97, 98, 99, 100, 101, 102, 103] R eioState).2 =
      .error (BP2.blockingIO "EIO" "x" 4) ∧
    (BP2.write [97, 98, 99, 100, 101, 102, 103] R eioState).1.writeBuf = [97, 98, 99, 100] := by
  constructor <;> rfl

/-- `_BufferedIOMixin.seek(pos, whence)` (:779-783), for every state and raw stream:
exactly one call `self.raw.seek(pos, whence)` (`AttributeError` after `detach`), whose
exception propagates; a `str` answer raises the `TypeError` of `new_position < 0`; a
negative int raises `OSError('seek() returned an invalid position')`; another int is
returned. -/
def MixSeekSpecOf (mixSeek : Int → Int → PM Int) :
    Prop := ∀ (p w : Int) (R : PH) (s : BufP),
  mixSeek p w R s =
    match BP2.onRaw "seek" (.seek p w) (fun r => r.seek p w) R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok (.error e)) => (s1, .error e)
    | (s1, .ok (.ok .wrong)) => (s1, .error (strLtErr "<"))
    | (s1, .ok (.ok (.int n))) =>
      if n < 0 then (s1, .error (osError "seek() returned an invalid position")) else (s1, .ok n)

/-- `MixSeekSpecOf` of the mirrored body. -/
def MixSeekSpec : Prop := MixSeekSpecOf BP2.mixSeek

theorem mixSeekSpec_proven : MixSeekSpec := by
  intro p w R s
  simp only [BP2.mixSeek, BP2.rawSeekRaw, BP2.bind_def]
  rcases BP2.onRaw "seek" (.seek p w) (fun r => r.seek p w) R s with ⟨s1, e | (e | (n | _))⟩
  · rfl
  · rfl
  · by_cases hn : n < 0 <;> simp [hn, BP2.ofPy, BP2.thr, BP2.pure_def]
  · rfl

/-- `seek(pos, whence)` of a `BufferedReader` (:1227-1236) and a `BufferedWriter`
(:1320-1325), for every state and raw stream: a `whence` outside `valid_seek_flags`
(0-4 on Linux, :21-24) raises `ValueError('invalid whence value')` with no call. A reader
then reads `self.closed` once (its exception propagates; true raises
`ValueError('seek of closed file')`), takes the read lock (held: the thread hangs),
for `whence == 1` subtracts the unread bytes from `pos` (as they are after the
`closed` call), and runs `MixSeekSpec`: its exception propagates with the read buffer
kept, and its position is returned with the read buffer emptied. A writer takes the write
lock, runs `_flush_unlocked` (its exception propagates, no seek) and then
`MixSeekSpec`. Each lock is released whatever happened. (`kind` 0 is a reader, 1 a
writer; `BufferedRandom.seek` is modelled apart.) -/
def BufSeekRWSpec : Prop := ∀ (p w : Int) (R : PH) (s : BufP), s.kind ≤ 1 →
  BP2.seek p w R s =
    if !BP2.validWhence w then (s, .error (.valueError "invalid whence value")) else
    if s.kind = 0 then
      match BP2.closed R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "seek of closed file"))
      | (s1, .ok false) =>
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        relock false <|
        match BP2.mixSeek (if w = 1 then p - (BP2.tail s1).length else p) w R { s1 with rl := true } with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) => ({ s2 with readBuf := [], readPos := 0 }, .ok (.int r))
    else
      if s.wl then ({ s with hung := true }, .error hangErr) else
      relock true <|
      match BP2.flushUnlocked (BP2.fuelOf s) R { s with wl := true } with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        match BP2.mixSeek p w R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) => (s2, .ok (.int r))

theorem bufSeekRWSpec_proven : BufSeekRWSpec := by
  intro p w R s hk2
  simp only [BP2.seek]
  by_cases hv : BP2.validWhence w = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false, BP2.bind_def, BP2.pure_def, BP2.get]
    by_cases hk : s.kind = 0
    · simp only [hk, ite_true, BP2.checkClosed, BP2.bind_def]
      rcases BP2.closed R s with ⟨s1, e | (_ | _)⟩
      · rfl
      · simp only [Bool.false_eq_true, ite_false, BP2.pure_def, withLock_r, relock]
        by_cases hr : s1.rl = true
        · simp [hr]
        · simp only [hr, Bool.false_eq_true, ite_false, BP2.bind_def, BP2.get, tail_rl]
          rcases BP2.mixSeek _ w R _ with ⟨s2, e | r⟩ <;>
            simp [BP2.resetRead, BP2.mod, BP2.pure_def, BP2.bind_def]
      · rfl
    · have hk1 : s.kind = 1 := by omega
      rw [if_neg hk, if_neg hk, if_pos hk1, withLock_w]
      by_cases hw : s.wl = true
      · simp [hw]
      · simp only [hw, Bool.false_eq_true, ite_false, relock, BP2.bind_def, BP2.get, fuelOf_wl]
        rcases BP2.flushUnlocked (BP2.fuelOf s) R _ with ⟨s1, e | _⟩
        · rfl
        · simp only [BP2.bind_def]
          rcases BP2.mixSeek p w R s1 with ⟨s2, e | r⟩ <;> rfl
  · simp [hv, BP2.thr, BP2.bind_def]

/-- One call `self.raw.truncate(q)` (`AttributeError` after `detach`): its exception
propagates, and whatever it answers is returned, not `q`. -/
def RawTruncAns (q : Option Int) (R : PH) (s : BufP) : BufP × Py Val :=
  match BP2.onRaw "truncate" (.truncate q) (fun r => r.truncate q) R s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok (.error e)) => (s1, .error e)
  | (s1, .ok (.ok a)) => (s1, .ok (.int a))

theorem rawTruncate_eq (q : Option Int) (R : PH) (s : BufP) :
    BP2.rawTruncate q R s = RawTruncAns q R s := by
  simp only [BP2.rawTruncate, RawTruncAns, BP2.bind_def]
  rcases BP2.onRaw "truncate" (.truncate q) (fun r => r.truncate q) R s with ⟨s1, e | (e | a)⟩ <;> rfl

/-- The harness raw answers its scripted `truncRet`, not the position, when it is set:
so a `truncate` that returned `pos` instead of the raw's answer is told apart. -/
theorem raw_truncate_answer (r : Raw) (q : Option Int) (a : Int) (hc : r.closed = false)
    (h0 : 0 ≤ q.getD r.pos) (h1 : q.getD r.pos ≤ 2 ^ 24) (ha : r.truncRet = some a) :
    (r.truncate q).2 = .ok a := by
  have h1' : ¬ (16777216 : Int) < q.getD (r.pos : Int) := by omega
  have h0' : ¬ q.getD (r.pos : Int) < 0 := by omega
  simp [Raw.truncate, hc, h0', h1', ha]

/-- `self.writable()` of a reader as `_checkWritable` reads it (:461): IOBase's
`False`, or the class's override (`True`, an int, truthy unless 0, or an exception). -/
def WsubTruthy : Option QStep → Bool
  | none => false
  | some .ok => true
  | some (.int v) => v != 0
  | some (.raise _ _) => false

/-- `truncate(pos)`, for every state, raw stream and reader class. A `BufferedReader`
(or a subclass) runs the mixin's (:791-804): `self.closed` once (its exception
propagates; true raises `ValueError('I/O operation on closed file.')`); then
`_checkWritable()` asks `self.writable()` (IOBase's `False`, or the class's override,
whose exception propagates); false raises `UnsupportedOperation('File or stream is not
writable.')`; true runs `self.flush()` (the mixin's, `BufFlushSpec`; its exception
propagates, no truncate); `pos=None` becomes `self.tell()` (`BufTellSpec`; its exception
propagates); then one call `self.raw.truncate(pos)`, whose answer is returned. A
`BufferedRandom` with `pos=None` first takes `pos = self.tell()` (`BufTellSpec`; its
exception propagates) (:1453-1457). Then `BufferedWriter.truncate(pos)` (:1289-1294),
`TruncateWSpec`. -/
def BufTruncateSpec : Prop := ∀ (p : Option Int) (R : PH) (s : BufP),
  BP2.truncate p R s =
    if s.kind = 0 then
      match BP2.closed R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "I/O operation on closed file."))
      | (s1, .ok false) =>
        match s1.wsub with
        | some (.raise c m) => (s1, .error (.named c m))
        | w =>
          if !WsubTruthy w then (s1, .error (unsupportedOp "File or stream is not writable.")) else
          match BP2.flush R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok _) =>
            match p with
            | some v => RawTruncAns (some v) R s2
            | none =>
              match BP2.tell R s2 with
              | (s3, .error e) => (s3, .error e)
              | (s3, .ok (.int t)) => RawTruncAns (some t) R s3
              | (s3, .ok _) => RawTruncAns none R s3
    else
      match (if s.kind = 2 ∧ p.isNone then
          match BP2.tell R s with
          | (s1, .error e) => (s1, .error e)
          | (s1, .ok (.int v)) => (s1, .ok (some v))
          | (s1, .ok _) => (s1, .ok p)
        else (s, .ok p) : BufP × Py (Option Int)) with
      | (s0, .error e) => (s0, .error e)
      | (s0, .ok q) => BP2.truncateW q R s0

/-- `BufferedWriter.truncate(pos)` (:1289-1294), the body `BufTruncateSpec` ends in: under
the write lock (held: the thread hangs), `_flush_unlocked` (its exception propagates, no
truncate); `pos=None` becomes `self.raw.tell()` as the raw answers it, unchecked (its
exception propagates); then one call `self.raw.truncate(pos)`, whose exception propagates
and whose answer (not `pos`) is returned (a `str` from `raw.tell()` reaches the harness
raw's `truncate`, which refuses it). The lock is released whatever happened. -/
def TruncateWSpecOf (truncateW : Option Int → PM Val) :
    Prop := ∀ (q : Option Int) (R : PH) (s0 : BufP),
  truncateW q R s0 =
    (if s0.wl then ({ s0 with hung := true }, .error hangErr) else
      relock true <|
      match BP2.flushUnlocked (BP2.fuelOf s0) R { s0 with wl := true } with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok ()) =>
        match q with
        | some v => RawTruncAns (some v) R s1
        | none =>
          match BP2.rawTellPlain R s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok (.int t)) => RawTruncAns (some t) R s2
          | (s2, .ok .wrong) =>
            match BP2.onRaw "truncate" (.truncate none) (fun r =>
                (r, (.error (if r.closed then rawClosedErr else strLtErr "<") : Py Unit))) R s2 with
            | (s3, .error e) => (s3, .error e)
            | (s3, .ok (.error e)) => (s3, .error e)
            | (s3, .ok (.ok ())) => (s3, .ok .none))

/-- `TruncateWSpecOf` of the mirrored body. -/
def TruncateWSpec : Prop := TruncateWSpecOf BP2.truncateW

theorem truncateWSpec_proven : TruncateWSpec := by
  intro q R s0
  simp only [BP2.truncateW, withLock_w, relock, ← rawTruncate_eq]
  by_cases hw : s0.wl = true
  · simp [hw]
  · simp only [hw, Bool.false_eq_true, ite_false, BP2.bind_def, BP2.get]
    have hf : BP2.fuelOf { s0 with wl := true } = BP2.fuelOf s0 := rfl
    rw [hf]
    rcases BP2.flushUnlocked (BP2.fuelOf s0) R _ with ⟨s1, e | _⟩
    · rfl
    · cases q with
      | some v => rfl
      | none =>
        simp only [BP2.bind_def]
        rcases BP2.rawTellPlain R s1 with ⟨s2, e | (t | _)⟩
        · rfl
        · rfl
        · simp only [BP2.bind_def, BP2.ofPy, BP2.pure_def]
          rcases BP2.onRaw "truncate" (.truncate none) _ R s2 with ⟨s3, e | (e | _)⟩ <;> rfl

theorem bufTruncateSpec_proven : BufTruncateSpec := by
  intro p R s
  simp only [BP2.truncate, BP2.bind_def, BP2.get]
  by_cases hk : s.kind = 0
  · simp only [hk, ite_true, BP2.mixTruncate, BP2.checkClosed, BP2.bind_def]
    rcases BP2.closed R s with ⟨s1, e | (_ | _)⟩
    · rfl
    · simp only [Bool.false_eq_true, ite_false, BP2.pure_def, BP2.bind_def, BP2.selfWritable,
        BP2.get]
      rcases hw : s1.wsub with _ | (_ | v | ⟨c, m⟩)
      · simp [WsubTruthy, QAns.truthy, BP2.thr, BP2.pure_def, BP2.bind_def]
      · simp only [WsubTruthy, QAns.truthy, BP2.pure_def, BP2.bind_def, Bool.not_true,
          Bool.false_eq_true, ite_false]
        rcases BP2.flush R s1 with ⟨s2, e | _⟩
        · rfl
        · cases p with
          | some v => simp only [← rawTruncate_eq]
          | none =>
            simp only [BP2.bind_def]
            rcases BP2.tell R s2 with ⟨s3, e | t⟩
            · rfl
            · cases t <;> (try (rename_i a; cases a)) <;> simp [rawTruncate_eq]
      · by_cases hv : v = 0
        · simp [hv, WsubTruthy, QAns.truthy, BP2.thr, BP2.pure_def, BP2.bind_def]
        · have ht : (!(v != 0)) = false := by simp [hv]
          simp only [WsubTruthy, QAns.truthy, BP2.pure_def, BP2.bind_def, ht, Bool.false_eq_true,
            ite_false]
          rcases BP2.flush R s1 with ⟨s2, e | _⟩
          · rfl
          · cases p with
            | some v => simp only [← rawTruncate_eq]
            | none =>
              simp only [BP2.bind_def]
              rcases BP2.tell R s2 with ⟨s3, e | t⟩
              · rfl
              · cases t <;> (try (rename_i a; cases a)) <;> simp [rawTruncate_eq]
      · rfl
    · rfl
  · simp only [hk, ite_false]
    by_cases h2 : s.kind = 2 ∧ p.isNone = true
    · obtain ⟨hk2, hp⟩ := h2
      cases p with
      | some v => simp at hp
      | none =>
        simp only [hk2, Option.isNone_none, and_self, ite_true, BP2.bind_def]
        rcases BP2.tell R s with ⟨s1, e | v⟩
        · rfl
        · cases v <;> (try (rename_i a; cases a)) <;> rfl
    · by_cases hk2 : s.kind = 2
      · cases p with
        | none => exact absurd ⟨hk2, rfl⟩ h2
        | some v => simp only [hk2, Option.isNone_some, Bool.false_eq_true, and_false, ite_false]
      · simp only [hk2, false_and, ite_false]

/-- `BufferedRandom.readinto(b)` and `readinto1(b)` (:1465-1467, :1477-1479; the
reader's are `_readinto`, :1170-1221), for every writable buffer of `len` bytes, state
and raw stream: a `BufferedRandom` first runs `self.flush()` (its exception
propagates); then `self.closed` once (its exception propagates; true raises
`ValueError('readinto of closed file')`); an empty buffer gives 0 with no lock and no
call; otherwise, under the read lock (held: the thread hangs), the loop of `_readinto`
(`BP2.readintoLoop`, :1191-1219) from `written = 0`; its exception propagates; the
answer is `written` and the buffer's new contents (bytes it did not store stay as they
were, here `0xff`). The lock is released whatever happened. -/
def BufReadintoSpec : Prop := ∀ (len : Nat) (one : Bool) (R : PH) (s : BufP),
  BP2.readinto len one R s =
    match randPre R s with
    | (s0, .error e) => (s0, .error e)
    | (s0, .ok ()) =>
      match BP2.closed R s0 with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "readinto of closed file"))
      | (s1, .ok false) =>
        if len = 0 then (s1, .ok (.list [.int 0, .bytes []])) else
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        relock false <|
        match BP2.readintoLoop len one (BP2.fuelOf s1 + len) 0 [] R { s1 with rl := true } with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (w, out)) =>
          (s2, .ok (.list [.int w, .bytes (out ++ List.replicate (len - out.length) 255)]))

theorem bufReadintoSpec_proven : BufReadintoSpec := by
  intro len one R s
  have core : ∀ s1 : BufP,
      (if len = 0 then (pure (Val.list [.int 0, .bytes []]) : PM Val) else do
        let s ← BP2.get
        let (w, out) ← BP2.withLock false (BP2.readintoLoop len one (BP2.fuelOf s + len) 0 [])
        pure (Val.list [.int w, .bytes (out ++ List.replicate (len - out.length) 255)])) R s1 =
      (if len = 0 then (s1, .ok (.list [.int 0, .bytes []])) else
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        relock false <|
        match BP2.readintoLoop len one (BP2.fuelOf s1 + len) 0 [] R { s1 with rl := true } with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (w, out)) =>
          (s2, .ok (.list [.int w, .bytes (out ++ List.replicate (len - out.length) 255)]))) := by
    intro s1
    by_cases hl : len = 0
    · simp [hl, BP2.pure_def]
    · simp only [hl, ite_false, BP2.bind_def, BP2.get, withLock_r, relock]
      by_cases hr : s1.rl = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ite_false]
        rcases BP2.readintoLoop len one (BP2.fuelOf s1 + len) 0 [] R { s1 with rl := true } with
          ⟨s2, e | ⟨w, out⟩⟩ <;> rfl
  have cc : ∀ s0 : BufP, (do
        BP2.checkClosed "readinto of closed file"
        if len = 0 then (pure (Val.list [.int 0, .bytes []]) : PM Val) else do
          let s ← BP2.get
          let (w, out) ← BP2.withLock false (BP2.readintoLoop len one (BP2.fuelOf s + len) 0 [])
          pure (Val.list [.int w, .bytes (out ++ List.replicate (len - out.length) 255)])) R s0 =
      (match BP2.closed R s0 with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "readinto of closed file"))
      | (s1, .ok false) =>
        if len = 0 then (s1, .ok (.list [.int 0, .bytes []])) else
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        relock false <|
        match BP2.readintoLoop len one (BP2.fuelOf s1 + len) 0 [] R { s1 with rl := true } with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (w, out)) =>
          (s2, .ok (.list [.int w, .bytes (out ++ List.replicate (len - out.length) 255)]))) := by
    intro s0
    simp only [BP2.checkClosed, BP2.bind_def]
    rcases BP2.closed R s0 with ⟨s1, e | (_ | _)⟩
    · rfl
    · simp only [Bool.false_eq_true, ite_false, BP2.pure_def]
      exact core s1
    · rfl
  simp only [BP2.readinto, BP2.flushIfRandom, BP2.bind_def, BP2.get, randPre]
  by_cases hk : s.kind = 2
  · simp only [hk, ite_true, BP2.bind_def]
    rcases BP2.flush R s with ⟨s0, e | v⟩
    · rfl
    · exact cc s0
  · simp only [hk, ite_false, BP2.pure_def]
    exact cc s

/-- The inquiries that delegate to the raw stream, for every state and raw stream:
`BufferedReader.readable()` (:1062-1063, also `BufferedRandom`'s),
`BufferedWriter.writable()` (:1258-1259) and `_BufferedIOMixin.seekable()` (:831-833)
make exactly one call `self.raw.readable()` / `writable()` / `seekable()`
(`AttributeError` after `detach`), whose exception propagates, and return its answer as
it is (any object the raw returns: `bool` or `int` here, not forced to `bool`). -/
def BufInquirySpec : Prop := ∀ (R : PH) (s : BufP),
  (s.kind ≠ 1 → BP2.stepOp .readable R s =
    match BP2.onRaw "readable" .readable (fun r => r.inquire r.canRead) R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok (.error e)) => (s1, .error e)
    | (s1, .ok (.ok a)) => (s1, .ok a.val)) ∧
  (s.kind ≠ 0 → BP2.stepOp .writable R s =
    match BP2.onRaw "writable" .writable (fun r => r.inquire r.canWrite) R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok (.error e)) => (s1, .error e)
    | (s1, .ok (.ok a)) => (s1, .ok a.val)) ∧
  BP2.stepOp .seekable R s =
    match BP2.onRaw "seekable" .seekable (fun r => r.inquire r.canSeek) R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok (.error e)) => (s1, .error e)
    | (s1, .ok (.ok a)) => (s1, .ok a.val)

theorem bufInquirySpec_proven : BufInquirySpec := by
  intro R s
  refine ⟨fun hk => ?_, fun hk => ?_, ?_⟩
  · simp only [BP2.stepOp, BP2.bind_def, BP2.get, hk, ite_false, BP2.inquiry]
    rcases BP2.onRaw "readable" .readable _ R s with ⟨s1, e | (e | a)⟩ <;> rfl
  · simp only [BP2.stepOp, BP2.bind_def, BP2.get, hk, ite_false, BP2.inquiry]
    rcases BP2.onRaw "writable" .writable _ R s with ⟨s1, e | (e | a)⟩ <;> rfl
  · simp only [BP2.stepOp, BP2.bind_def, BP2.get, BP2.inquiry]
    rcases BP2.onRaw "seekable" .seekable _ R s with ⟨s1, e | (e | a)⟩ <;> rfl

end PyLean.PyIO
